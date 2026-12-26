import Patterns.FiniteAxisUniversal

/-!
# A constant-branching difference recursion

The sum of p displaced rows telescopes by Pascal's identity. This
works before removing the boundary contribution and at every activity.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis

variable {Z : ℝ} (m : Model Z) {p : ℕ}

theorem row_empty (hp : 1 ≤ p) (s n r a : ℕ) (h : n < a+s+r/2) :
    row m p s n r a = 0 := by
  have he (i : ℕ) (hi : n < i+s) : shifted n s i = 0 := by
    unfold shifted
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    rfl
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => rw [row,he _ (by omega)]
    | 1 =>
      rw [row,he a (by omega),mul_zero,add_zero]
      exact Finset.sum_eq_zero fun i _ => he _ (by omega)
    | j+2 =>
      rw [row,ih j (by omega) (a+p) (by omega),mul_zero,add_zero]
      exact Finset.sum_eq_zero fun i _ => ih (j+1) (by omega) _ (by omega)

theorem shift_sum (hp : 1 ≤ p) (n a s r : ℕ) :
    (∑ i ∈ Finset.range p, row m p s n r (a+i+1)) =
      row m p (s+1) n r a - row m p (s+1) n r (a+p) := by
  have step (b : ℕ) : row m p s n r (b+1) =
      row m p (s+1) n r b - row m p (s+1) n r (b+1) := by
    rw [row_shift m p s n r (b+1),row_shift m p (s+1) n r b,
      row_shift m p (s+1) n r (b+1)]
    by_cases h : b+1 ≤ n
    · rw [if_pos h, if_pos (show b ≤ n by omega), if_pos h,
        show n-b=n-(b+1)+1 by omega, row_pascal]
      ring
    rw [if_neg h, if_neg h]
    split
    · rw [row_empty m hp _ _ _ _ (by omega),sub_zero]
    simp
  simp only [step]
  exact (Finset.sum_range_sub' (fun i => row m p (s+1) n r (a+i)) p).trans (by simp)

theorem one (hp : 1 ≤ p) (s n a : ℕ) :
    row m p s n 1 a = shifted n (s+1) a - shifted n (s+1) (a+p) +
      m.boundary * shifted n s a := by
  have h := shift_sum m hp n a s 0
  simp only [row] at h
  rw [row,h]

theorem step (hp : 1 ≤ p) (s n r a : ℕ) :
    row m p s n (r+2) a =
      row m p (s+1) n (r+1) a - row m p (s+1) n (r+1) (a+p) +
      m.z * row m p s n r (a+p) := by
  rw [row,shift_sum m hp]

end Patterns.Weighted.FiniteAxis
