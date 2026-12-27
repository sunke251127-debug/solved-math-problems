import Patterns.UniformRows

/-!
# A Pascal sum for one degree step

Shifting both the upper index and the boundary gives the same row.
Summing the Pascal identity keeps all end effects, even for degree zero.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Finset

variable {Z : ℝ} (m : Model Z) {p s n r a t : ℕ}

theorem pascal (p s n r a : ℕ) :
    row m p (s+1) n r a = row m p (s+1) n r (a+1) + row m p s n r (a+1) := by
  rw [← row_pascal m p n s r (a+1),row_shift m p (s+1) n r a,
    row_shift m p (s+1) (n+1) r (a+1)]
  simp

theorem sum_shift (p s n r a t : ℕ) :
    row m p (s+1) n r a = block t (row m p s n r) a + row m p (s+1) n r (a+t) := by
  unfold block
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,pascal m p s n r (a+t),show a+t.succ = a+t+1 by omega]
    ring

theorem degree_upper (p s n r a : ℕ) :
    row m p (s+1) n r a ≤ (n:ℝ) * row m p s n r a := by
  have he : row m p (s+1) n r (a+n) = 0 := by
    rw [pascal, outside m (by omega : n < a+n+1),
      outside m (by omega : n < a+n+1), add_zero]
  rw [sum_shift m p s n r a n,he,add_zero]
  exact block_le (anti m p s n r) _ _

theorem degree_lower (p s n r a t : ℕ) :
    (t:ℝ) * row m p s n r (a+t) ≤ row m p (s+1) n r a := by
  rw [sum_shift m p s n r a t]
  refine le_trans ?_ (le_add_of_nonneg_right (nonnegative m _ _ _ _ _))
  calc
    _ = ∑ _i ∈ range t, row m p s n r (a+t) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ i ∈ range t, row m p s n r (a+i+1) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact anti m p s n r (by omega)

theorem rectangle (ht : t ≤ p) (s n r a l : ℕ) :
    (t:ℝ) * l * row m p s n r (a+t+l) ≤ row m p (s+1) n (r+1) a := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (degree_lower m p s n r (a+t) l)
    (Nat.cast_nonneg t)).trans (step_lower m ht (s+1) n r a)

end Patterns.Weighted.Uniform
