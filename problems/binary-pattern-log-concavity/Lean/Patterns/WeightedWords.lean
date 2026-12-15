import Patterns.TwoRunWords
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Literal two-run statistics, with both choices of direction.
The fixed last bit is one. All overlapping occurrences are counted. -/

noncomputable section
namespace Patterns.Weighted

open TwoRun

/-- The exponents here are actual run lengths, not shifted parameters. -/
def block (u : Bool) (a b : ℕ) : List Bool :=
  List.replicate a u ++ List.replicate b (!u)

/-- Sum over all words from the outside in, leaving the final one fixed later. -/
def sumWords : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => sumWords n (fun w => f (false :: w) + f (true :: w))

private theorem sw_add (n : ℕ) (f g : List Bool → ℝ) :
    sumWords n (fun p => f p + g p) = sumWords n f + sumWords n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumWords]
    rw [← ih]
    congr 1
    funext p
    ring

private theorem sw_zero (n : ℕ) : sumWords n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [sumWords, zero_add] using ih

private theorem sw_mul (n : ℕ) (z : ℝ) (f : List Bool → ℝ) :
    sumWords n (fun p => z*f p) = z*sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumWords, ← mul_add, ih]

private def pref (r : List Bool) (n : ℕ) (f : List Bool → ℝ) :=
  sumWords n (fun p => if r.isPrefixOf (p ++ [true]) then f (p ++ [true]) else 0)

private theorem pref_cons (x : Bool) (r : List Bool) (n : ℕ) (f : List Bool → ℝ) :
    pref (x :: r) (n+1) f = pref r n (fun w => f (x :: w)) := by
  cases x <;> simp [pref, sumWords, List.isPrefixOf_cons₂]

private theorem pref_strip (r : List Bool) (x : Bool) (n : ℕ) (f : List Bool → ℝ) :
    pref (r ++ [x]) n f =
      if r.length ≤ n then pref [x] (n-r.length) (fun w => f (r ++ w)) else 0 := by
  induction r generalizing n f with
  | nil => simp
  | cons y r ih =>
    cases n with
    | zero =>
      have ht : (r ++ [x]).isPrefixOf [] = false := by cases r <;> rfl
      simp [pref, sumWords, List.isPrefixOf_cons₂, ht]
    | succ n => simp [pref_cons, ih]

private theorem pref_split (u : Bool) (n : ℕ) (f : List Bool → ℝ) :
    sumWords n (fun p => f (p ++ [true])) = pref [u] n f + pref [!u] n f := by
  unfold pref
  rw [← sw_add]
  congr 1
  funext p
  cases p with
  | nil => cases u <;> simp
  | cons y ys => cases u <;> cases y <;> simp [List.isPrefixOf_cons₂]

private theorem occ_cons (r : List Bool) (u : Bool) (w : List Bool) :
    occurrences r (u :: w) = (if r.isPrefixOf (u :: w) then 1 else 0) + occurrences r w := by
  rw [occurrences]

private theorem pref_short (u : Bool) (a b i : ℕ) (hi : i ≤ a) (xs : List Bool) :
    (block u (a+1) b).isPrefixOf (List.replicate i u ++ (!u) :: xs) = false := by
  induction i generalizing a with
  | zero => cases u <;> rfl
  | succ i ih =>
    cases a with
    | zero => omega
    | succ a =>
      simpa only [block, List.replicate_succ, List.cons_append, List.isPrefixOf_cons₂_self]
        using ih a (by omega)

private theorem drop_first (u : Bool) (a b i : ℕ) (hi : i ≤ a) (xs : List Bool) :
    occurrences [!u,u] (List.replicate i u ++ (!u) :: xs) = occurrences [!u,u] ((!u) :: xs) ∧
    occurrences (block u (a+1) (b+1)) (List.replicate i u ++ (!u) :: xs) =
      occurrences (block u (a+1) (b+1)) ((!u) :: xs) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    have h := pref_short u a (b+1) (i+1) hi xs
    rw [List.replicate_succ, List.cons_append] at h ⊢
    rw [occurrences, occ_cons (block u (a+1) (b+1)) u _]
    simp [h, h1, h2, List.isPrefixOf_cons₂]

private theorem drop_second (u : Bool) (a b i : ℕ) (xs : List Bool) :
    occurrences [!u,u] (List.replicate i (!u) ++ (!u) :: xs) = occurrences [!u,u] ((!u) :: xs) ∧
    occurrences (block u (a+1) (b+1)) (List.replicate i (!u) ++ (!u) :: xs) =
      occurrences (block u (a+1) (b+1)) ((!u) :: xs) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : [u].isPrefixOf (List.replicate i (!u) ++ (!u) :: xs) = false := by
      cases i <;> cases u <;> rfl
    rw [List.replicate_succ, List.cons_append, occurrences,
      occ_cons (block u (a+1) (b+1)) (!u) _]
    rw [ih.1, ih.2]
    simp [block, List.replicate_succ, List.isPrefixOf_cons₂, h]

private theorem drop_hit (u : Bool) (a b : ℕ) (xs : List Bool) :
    occurrences [!u,u] (block u a b ++ (!u) :: xs) = occurrences [!u,u] ((!u) :: xs) ∧
    occurrences (block u (a+1) (b+1)) (block u a b ++ (!u) :: xs) =
      occurrences (block u (a+1) (b+1)) ((!u) :: xs) := by
  rw [block, List.append_assoc]
  cases b with
  | zero => exact drop_first u a 0 a le_rfl xs
  | succ b =>
    rw [List.replicate_succ, List.cons_append]
    have h := drop_first u a (b+1) a le_rfl (List.replicate b (!u) ++ (!u) :: xs)
    rw [h.1, h.2]
    simpa only [List.replicate_succ, List.cons_append] using drop_second u a (b+1) (b+1) xs

/-- Both statistics have independent markers. The base transition starts
with the bit opposite to the first bit of the extra block. -/
def marked (u : Bool) (a b : ℕ) (f : ℕ → ℕ → ℝ) (w : List Bool) : ℝ :=
  f (occurrences [!u,u] w) (occurrences (block u (a+1) (b+1)) w)

def piece (u v : Bool) (a b n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  pref [v] n (marked u a b f)

private theorem piece_other (u : Bool) (a b n : ℕ) (f : ℕ → ℕ → ℝ) :
    piece u (!u) a b (n+1) f = piece u u a b n (fun i j => f (1+i) j) +
      piece u (!u) a b n f := by
  unfold piece
  rw [pref_cons]
  unfold pref
  rw [← sw_add]
  congr 1
  funext p
  cases p with
  | nil => cases u <;> simp [marked, occurrences, block, List.replicate_succ,
                             List.isPrefixOf_cons₂]
  | cons y ys =>
    cases u <;> cases y <;>
      simp [marked, occurrences, block, List.replicate_succ, List.isPrefixOf_cons₂]

private def hits (u : Bool) (a b n : ℕ) (f : ℕ → ℕ → ℝ) :=
  pref (block u a (b+1)) n (marked u a b f)

private theorem hits_eq (u : Bool) (a b n : ℕ) (f : ℕ → ℕ → ℝ) :
    hits u a b n f =
      if a+b ≤ n then piece u (!u) a b (n-(a+b)) f else 0 := by
  have h : block u a (b+1) = block u a b ++ [!u] := by
    simp [block, List.replicate_succ']
  have hlen : (block u a b).length = a+b := by simp [block]
  unfold hits
  rw [h, pref_strip, hlen]
  split
  · unfold piece pref
    congr 1
    funext p
    split
    next hh =>
      obtain ⟨xs,hx⟩ : ∃ xs, p ++ [true] = (!u) :: xs := by
        cases p with
        | nil => cases u <;> simp_all
        | cons y ys =>
          cases y <;> cases u <;> simp_all [List.isPrefixOf_cons₂]
      rw [hx]
      simp only [marked]
      rw [(drop_hit u a b xs).1, (drop_hit u a b xs).2]
    next => rfl
  · rfl

private theorem piece_start (u : Bool) (a b n : ℕ) (f : ℕ → ℕ → ℝ) :
    piece u u a b (n+1) f +
        (if a+b ≤ n then piece u (!u) a b (n-(a+b)) f else 0) =
      (piece u u a b n f + piece u (!u) a b n f) +
        (if a+b ≤ n then piece u (!u) a b (n-(a+b)) (fun i j => f i (1+j)) else 0) := by
  rw [← hits_eq, ← hits_eq]
  unfold piece hits
  rw [← pref_split, pref_cons]
  unfold pref
  rw [← sw_add, ← sw_add]
  congr 1
  funext p
  have h (w : List Bool) :
      marked u a b f (u :: w) =
        f (occurrences [!u,u] w) ((if (block u a (b+1)).isPrefixOf w then 1 else 0) +
          occurrences (block u (a+1) (b+1)) w) := by
    unfold marked
    rw [occurrences, occ_cons (block u (a+1) (b+1)) u _]
    simp only [block, List.replicate_succ, List.cons_append, List.isPrefixOf_cons₂_self]
    cases u <;> simp [List.isPrefixOf_cons₂]
  simp only [List.isPrefixOf_nil_left, if_true, h]
  split <;> simp [marked, add_comm]

/-- At each actual hit the total increments by one and the weight gains z. -/
def mark (z : ℝ) (k i j : ℕ) := if i+j = k then z^j else 0

def part (u v : Bool) (a b n k : ℕ) (z : ℝ) := piece u v a b n (mark z k)

theorem part_initial (u v : Bool) (a b k : ℕ) (z : ℝ) :
    part u v a b 0 k z = if v = true ∧ k = 0 then 1 else 0 := by
  cases u <;> cases v <;>
    simp [part, piece, pref, sumWords, marked, mark, occurrences, block, eq_comm,
      List.replicate_succ, List.isPrefixOf_cons₂]

theorem other_step (u : Bool) (a b n k : ℕ) (z : ℝ) :
    part u (!u) a b (n+1) k z =
      (if k = 0 then 0 else part u u a b n (k-1) z) + part u (!u) a b n k z := by
  unfold part
  rw [piece_other]
  congr 1
  cases k with
  | zero =>
    have h : (fun i j => mark z 0 (1+i) j) = (fun _ _ => 0) := by
      funext i j
      simp [mark]
    rw [h]
    simp [piece, pref, marked, sw_zero]
  | succ k =>
    have h : (fun i j => mark z (k+1) (1+i) j) = mark z k := by
      funext i j
      simp only [mark, show 1+i+j = i+j+1 by omega, Nat.succ.injEq]
    rw [h]
    rfl

theorem start_step (u : Bool) (a b n k : ℕ) (z : ℝ) :
    part u u a b (n+1) k z +
        (if a+b ≤ n then part u (!u) a b (n-(a+b)) k z else 0) =
      part u u a b n k z + part u (!u) a b n k z +
        (if k = 0 then 0 else z *
          (if a+b ≤ n then part u (!u) a b (n-(a+b)) (k-1) z else 0)) := by
  unfold part
  rw [piece_start]
  congr 1
  cases k with
  | zero =>
    have h : (fun i j => mark z 0 i (1+j)) = (fun _ _ => 0) := by
      funext i j
      simp [mark]
    rw [h]
    simp [piece, pref, marked, sw_zero]
  | succ k =>
    have h (i j : ℕ) : mark z (k+1) i (1+j) = z * mark z k i j := by
      simp [mark, ← Nat.add_assoc, pow_succ', Nat.add_comm 1 j]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
    split
    · unfold piece pref marked
      rw [← sw_mul]
      congr 1
      funext p
      split <;> simp [h]
    · simp


/-- Literal weighted count. The base is the two-bit word [v,!v] and the
extra factor is u^a (!u)^b, with the actual exponents. -/
def count (v u : Bool) (a b : ℕ) (z : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, k => sumWords n fun p =>
      mark z k (occurrences [v,!v] (p ++ [true]))
        (occurrences (block u a b) (p ++ [true]))

theorem count_reverse (u : Bool) (a b n k : ℕ) (z : ℝ) :
    count (!u) u (a+1) (b+1) z (n+1) k =
      part u u a b n k z + part u (!u) a b n k z := by
  simpa only [count, Bool.not_not, part, piece, marked] using
    pref_split u n (marked u a b (mark z k))

/-- On words ending in one, the number of rises is determined by the
number of descents and the first bit. -/
theorem balance (p : List Bool) :
    occurrences [false,true] (p ++ [true]) =
      occurrences [true,false] (p ++ [true]) +
        (if [false].isPrefixOf (p ++ [true]) then 1 else 0) := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    rw [List.cons_append, occurrences, occ_cons [true,false] u _, ih]
    cases p with
    | nil => cases u <;> decide
    | cons v p =>
      cases u <;> cases v <;>
        simp only [List.cons_append, List.isPrefixOf_cons₂,
          List.isPrefixOf_nil_left] <;> simp <;> omega

theorem count_up (a b n k : ℕ) (z : ℝ) :
    count false false (a+1) (b+1) z (n+1) k =
      part false true a b n k z +
        (if k = 0 then 0 else part false false a b n (k-1) z) := by
  cases k with
  | zero =>
    simp only [count, part, piece, pref, marked, if_true, add_zero]
    congr 1
    funext p
    simp only [Bool.not_false, balance]
    cases p with
    | nil => simp
    | cons v p => cases v <;> simp [mark, List.isPrefixOf_cons₂]
  | succ k =>
    simp only [count, part, piece, pref, marked, Nat.succ_ne_zero, if_false,
      Nat.add_one_sub_one]
    rw [← sw_add]
    congr 1
    funext p
    simp only [Bool.not_false, balance]
    have h (i j : ℕ) : mark z (k+1) (i+1) j = mark z k i j := by
      simp [mark, show i+1+j=i+j+1 by omega]
    cases p with
    | nil => simp
    | cons v p => cases v <;> simp [h, List.isPrefixOf_cons₂]

theorem count_down (a b n k : ℕ) (z : ℝ) :
    count true true (a+1) (b+1) z (n+1) k =
      part true true a b n k z + part true false a b n (k+1) z := by
  simp only [count, part, piece, pref, marked]
  rw [← sw_add]
  congr 1
  funext p
  simp only [Bool.not_true, balance]
  have h (i j : ℕ) : mark z (k+1) (i+1) j = mark z k i j := by
    simp [mark, show i+1+j=i+j+1 by omega]
  cases p with
  | nil => simp
  | cons v p => cases v <;> simp [h, List.isPrefixOf_cons₂]

end Patterns.Weighted
