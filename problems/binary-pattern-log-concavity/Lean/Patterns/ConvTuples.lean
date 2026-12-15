import Patterns.ConvSum
import Patterns.WordModel

/-! Literal tuples of binary words, each ending in one. Every component
is scored separately and must meet its own minimum before summation. -/

noncomputable section
namespace Patterns.Conv
open Finset

/-- d is the number of discarded low scores in every word. The total
actual score is k + d * ns.length. A length zero word is inadmissible. -/
def tuples (d : ℕ) : List ℕ → ℕ → ℕ
  | [], k => if k = 0 then 1 else 0
  | 0 :: _, _ => 0
  | (n+1) :: ns, k => wordSum n fun p =>
      let u := patternScore (p ++ [true])
      if d ≤ u ∧ u ≤ d+k then tuples d ns (k-(u-d)) else 0

private theorem word_mul (n : ℕ) (f : List Bool → ℕ) (w : ℕ) :
    wordSum n f * w = wordSum n (fun p => f p * w) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [wordSum, ih, Nat.add_mul]

private theorem word_sum (n k : ℕ) (f : ℕ → List Bool → ℕ) :
    (∑ i ∈ range k, wordSum n (f i)) = wordSum n (fun p => ∑ i ∈ range k, f i p) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum]
    exact ih (fun i p => f i (false :: p) + f i (true :: p)) |>.trans (by simp [sum_add_distrib])

private theorem select_score (d k u : ℕ) (f : ℕ → ℕ) :
    (if d ≤ u ∧ u ≤ d+k then f (k-(u-d)) else 0) =
    ∑ i ∈ range (k+1), (if u = d+i then 1 else 0) * f (k-i) := by
  split
  · rw [sum_eq_single (u-d)]
    · rw [if_pos (by omega : u = d+(u-d)), one_mul]
    · intro i _ hne
      rw [if_neg (by omega : u ≠ d+i), zero_mul]
    · intro h
      exact False.elim (h (mem_range.mpr (by omega)))
  · symm
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [if_neg (by omega : u ≠ d+i), zero_mul]

theorem tuples_cons (d n : ℕ) (ns : List ℕ) (k : ℕ) :
    tuples d (n::ns) k =
      ∑ i ∈ range (k+1), wordCount n (d+i) * tuples d ns (k-i) := by
  cases n with
  | zero => simp [tuples, wordCount]
  | succ n =>
    simp only [tuples, wordCount, word_mul]
    rw [word_sum]
    exact congrArg (wordSum n) (funext fun p => select_score d k _ (tuples d ns))

def counts (n : ℕ) (k : ℕ) : ℝ := wordCount n k
def tupleRow (d : ℕ) (ns : List ℕ) (k : ℕ) : ℝ := tuples d ns k

theorem tupleRow_cons (d n : ℕ) (ns : List ℕ) :
    tupleRow d (n::ns) = convolve (fun i => counts n (d+i)) (tupleRow d ns) := by
  funext k
  simp only [tupleRow, tuples_cons, convolve, counts, Nat.cast_sum, Nat.cast_mul]

theorem tuples_one (d n k : ℕ) : tuples d [n] k = wordCount n (d+k) := by
  rw [tuples_cons, sum_eq_single k]
  · simp [tuples]
  · intro i hi hne
    have := mem_range.mp hi
    simp [tuples, show k-i ≠ 0 by omega]
  · simp

theorem tupling_one (ns : List ℕ) : tupleRow 0 (1::ns) = tupleRow 0 ns := by
  funext k
  simp [tupleRow, tuples, wordSum, patternScore]

end Patterns.Conv
