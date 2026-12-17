import Patterns.NestedTransfer

/-! Capping the contribution of each zero run. The leading prefix is
arbitrary, and the following one closes any trailing zero run. -/

noncomputable section
namespace Patterns.Nested

open TwoRun Weighted

def staircase : Chain where
  a i := i+1
  b _ := 0
  ha _ _ h := Nat.add_le_add_right h 1
  hb := fun _ _ _ => le_rfl
  hp := by simp

def zeros (i : ℕ) := List.replicate i false

private def indicator (r w : List Bool) : ℕ :=
  if r.isPrefixOf w then 1 else 0

private theorem split_prefix (i : ℕ) (p : List Bool) :
    indicator (zeros i) (p ++ [true]) =
      indicator (block false i 1) (p ++ [true]) + indicator (zeros (i+1)) (p ++ [true]) := by
  induction i generalizing p with
  | zero =>
    cases p with
    | nil => decide
    | cons x xs => cases x <;> rfl
  | succ i ih =>
    cases p with
    | nil => rfl
    | cons x xs =>
      cases x with
      | false =>
        simpa only [indicator, zeros, block, List.replicate_succ, List.cons_append,
          List.isPrefixOf_cons₂_self] using ih xs
      | true => rfl

private theorem split_occ (i : ℕ) (p : List Bool) :
    occurrences (zeros (i+1)) (p ++ [true]) =
      occurrences (block false (i+1) 1) (p ++ [true]) +
        occurrences (zeros (i+2)) (p ++ [true]) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    have h := split_prefix (i+1) (x :: xs)
    simp only [indicator, List.cons_append, show i+1+1=i+2 by omega] at h
    rw [List.cons_append, occurrences, occ_cons (block false (i+1) 1),
      occ_cons (zeros (i+2)), ih]
    omega

private theorem zeros_end (i : ℕ) (p : List Bool) :
    occurrences (zeros (i+1)) (p ++ [true]) = occurrences (zeros (i+1)) p := by
  have h (j : ℕ) (w : List Bool) :
      (zeros j).isPrefixOf (w ++ [true]) = (zeros j).isPrefixOf w := by
    induction j generalizing w with
    | zero => rfl
    | succ j ih =>
      cases w with
      | nil => rfl
      | cons x xs =>
        cases x with
        | false => simpa only [zeros, List.replicate_succ, List.cons_append,
            List.isPrefixOf_cons₂_self] using ih xs
        | true => rfl
  induction p with
  | nil => rfl
  | cons x xs ih =>
    have hs := h (i+1) (x :: xs)
    rw [List.cons_append] at hs ⊢
    rw [occ_cons, occ_cons _ x xs, hs, ih]

/-- One count per zero, excluding those with at least l+1 further
consecutive zeros. Every position of the long zero factor counts. -/
def capped (l : ℕ) (w : List Bool) :=
  occurrences [false] w - occurrences (zeros (l+2)) w

theorem capped_score (l : ℕ) (w : List Bool) :
    occurrences [false,true] (w ++ [true]) + staircase.extra false l (w ++ [true]) =
      capped l w := by
  have aux : occurrences (zeros 1) (w ++ [true]) =
      occurrences [false,true] (w ++ [true]) + staircase.extra false l (w ++ [true]) +
        occurrences (zeros (l+2)) (w ++ [true]) := by
    induction l with
    | zero => exact split_occ 0 w
    | succ i ih =>
      have h := split_occ (i+1) w
      rw [show i+1+1=i+2 by omega] at h
      rw [ih, Chain.extra]
      change _ + occurrences (zeros (i+2)) (w ++ [true]) =
        occurrences [false,true] (w ++ [true]) +
          (staircase.extra false i (w ++ [true]) +
            occurrences (block false (i+2) 1) (w ++ [true])) + _
      rw [h]
      omega
  rw [zeros_end 0, zeros_end (l+1)] at aux
  unfold capped
  rw [show l+1+1=l+2 by omega] at aux
  change occurrences [false] w = _ at aux
  omega

/-- Model III with any nested unit-step thresholds equals the
distribution of a run statistic on a completely free word. -/
theorem capped_count (p : Chain) (l : ℕ) (h : ∀ i < l, p.width i = i+1) (N k : ℕ) :
    p.count false false l 1 (N+1) k = sumWords N (fun w => if capped l w = k then 1 else 0) := by
  rw [p.count_congr staircase false false l (fun i hi => h i hi)]
  simp only [Chain.count, Chain.joint, mark, one_pow, Bool.not_false, capped_score]

end Patterns.Nested
