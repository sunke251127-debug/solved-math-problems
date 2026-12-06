import Std

namespace Patterns

/-- Number of occurrences of the two factors, including overlapping occurrences. -/
def patternScore : List Bool → Nat
  | [] => 0
  | b :: xs =>
    (match b, xs with
      | true, false :: _ => 1
      | false, true :: true :: _ => 1
      | _, _ => 0) + patternScore xs

/-- Sum over all binary prefixes of exactly the specified length. -/
def wordSum : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n + 1, f => wordSum n (fun p => f (false :: p) + f (true :: p))

/-- Words of length n ending in one, grouped by their literal pattern count. -/
def wordCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => wordSum n (fun p => if patternScore (p ++ [true]) = k then 1 else 0)

theorem wordSum_add (n : Nat) (f g : List Bool → Nat) :
    wordSum n (fun p => f p + g p) = wordSum n f + wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum]
    rw [← ih]
    congr 1
    funext p
    omega

/-- Explicit enumeration used to characterize the unrestricted prefix sum. -/
def binaryPrefixes : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (binaryPrefixes n).map (false :: ·) ++ (binaryPrefixes n).map (true :: ·)

theorem mem_binaryPrefixes (n : Nat) (p : List Bool) :
    p ∈ binaryPrefixes n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [binaryPrefixes]
  | succ n ih =>
    cases p with
    | nil => simp [binaryPrefixes]
    | cons b p => cases b <;> simp [binaryPrefixes, ih]

theorem nodup_binaryPrefixes (n : Nat) : (binaryPrefixes n).Nodup := by
  induction n with
  | zero => simp [binaryPrefixes]
  | succ n ih =>
    rw [binaryPrefixes, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · simpa [List.Nodup, List.pairwise_map] using ih
    · simpa [List.Nodup, List.pairwise_map] using ih
    · simp

private theorem countP_eq_wordSum (n : Nat) (f : List Bool → Bool) :
    (binaryPrefixes n).countP f = wordSum n (fun p => if f p then 1 else 0) := by
  induction n generalizing f with
  | zero => simp [binaryPrefixes, wordSum, List.countP_cons]
  | succ n ih =>
    rw [binaryPrefixes, List.countP_append, List.countP_map, List.countP_map,
        ih, ih, wordSum, ← wordSum_add]
    rfl

theorem wordCount_eq_countP (n k : Nat) :
    wordCount (n+1) k =
    (binaryPrefixes n).countP (fun p => decide (patternScore (p ++ [true]) = k)) := by
  simp [wordCount, countP_eq_wordSum]

theorem wordSum_congr_length {n : Nat} {f g : List Bool → Nat}
    (h : ∀ p, p.length = n → f p = g p) : wordSum n f = wordSum n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply ih
    intro p hp
    dsimp
    rw [h (false :: p) (by simp [hp]), h (true :: p) (by simp [hp])]

inductive PrefixPhase | zero | shortOne | longOne
  deriving DecidableEq, Repr

/-- Phase of the word p ++ [true]. Short means its initial run of ones has length one. -/
def prefixPhase : List Bool → PrefixPhase
  | [] => .shortOne
  | false :: _ => .zero
  | true :: p => if prefixPhase p = .zero then .shortOne else .longOne

/-- Number of zero runs in p ++ [true]. -/
def zeroRuns : List Bool → Nat
  | [] => 0
  | b :: p => (if b = false ∧ prefixPhase p ≠ .zero then 1 else 0) + zeroRuns p

theorem zeroRuns_le_length (p : List Bool) : zeroRuns p ≤ p.length := by
  induction p with
  | nil => decide
  | cons b p ih => simp only [zeroRuns, List.length_cons]; split <;> omega

private theorem phase_cons_one (p : List Bool) :
    prefixPhase (true :: p) = (if p.head? = some false then .shortOne else .longOne) := by
  cases p with
  | nil => rfl
  | cons b p => cases b <;> simp [prefixPhase] <;> split <;> decide

theorem patternScore_prepend (p : List Bool) (b : Bool) :
    patternScore (b :: (p ++ [true])) =
      (if b = true ∧ prefixPhase p = .zero ∨ b = false ∧ prefixPhase p = .longOne then 1 else 0) +
      patternScore (p ++ [true]) := by
  simp only [patternScore]
  cases p with
  | nil => cases b <;> decide
  | cons x p =>
    cases x with
    | false => cases b <;> simp [prefixPhase] <;> split <;> decide
    | true =>
      rw [phase_cons_one]
      cases p with
      | nil => cases b <;> decide
      | cons y p => cases y <;> cases b <;> simp

/-- Indicator for a prefix phase, number of zero runs, and pattern count.
    Integer indices give zero on the boundary without truncated subtraction. -/
def wordIndicator (a : PrefixPhase) (q k : Int) (p : List Bool) : Nat :=
  if prefixPhase p = a ∧ (zeroRuns p : Int) = q ∧ (patternScore (p ++ [true]) : Int) = k
  then 1 else 0

def refinedWords (n : Nat) (a : PrefixPhase) (q k : Int) : Nat :=
  wordSum n (wordIndicator a q k)

private theorem idx (a k : Int) : 1 + a = k ↔ a = k-1 := by
  omega

theorem refined_zero_succ (n : Nat) (q k : Int) :
    refinedWords (n+1) .zero q k =
      refinedWords n .zero q k + refinedWords n .shortOne (q-1) k +
      refinedWords n .longOne (q-1) (k-1) := by
  unfold refinedWords
  simp only [wordSum, ← wordSum_add]
  congr 1
  funext p
  cases e : prefixPhase p <;>
    simp [wordIndicator, prefixPhase, zeroRuns, patternScore_prepend, e, idx]

theorem refined_short_succ (n : Nat) (q k : Int) :
    refinedWords (n+1) .shortOne q k = refinedWords n .zero q (k-1) := by
  unfold refinedWords
  simp only [wordSum]
  congr 1
  funext p
  cases e : prefixPhase p <;>
    simp [wordIndicator, prefixPhase, zeroRuns, patternScore_prepend, e, idx]

theorem refined_long_succ (n : Nat) (q k : Int) :
    refinedWords (n+1) .longOne q k =
      refinedWords n .shortOne q k + refinedWords n .longOne q k := by
  unfold refinedWords
  simp only [wordSum, ← wordSum_add]
  congr 1
  funext p
  cases e : prefixPhase p <;>
    simp [wordIndicator, prefixPhase, zeroRuns, patternScore_prepend, e, idx]

end Patterns
