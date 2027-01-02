import Patterns.AxisFlowTrioError

/-!
# Uniform and score-dependent loss factors

Moving from the binomial degree to the actual score gives
a loss of at most z/max(7,k+2). The minimum of 32 in
the preceding bound covers k=4.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv RowNewton

variable {p k r s i j n a b t u d K P : ℕ} {e : Bool} {Z z x y w A B C M L D : ℝ}
  {m : Model Z} {c : Center}

namespace Trio

def divisor (k : ℕ) := max 7 ((k:ℝ)+2)

theorem divisor_pos (k : ℕ) : 0 < divisor k :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem sufficient (hk : 4 ≤ k) :
    divisor k*((k:ℝ)+1)^2 ≤ ((k:ℝ)+2)*fee k := by
  rcases eq_or_lt_of_le hk with h|h
  · subst k
    norm_num [divisor,fee]
  have hl : 7 ≤ (k:ℝ)+2 := by
    have ha : 5 ≤ (k:ℝ) := by exact_mod_cast h
    linarith
  rw [divisor,max_eq_right hl]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

theorem score_error (hk : 4 ≤ k) (hz : 0 ≤ z)
    (hf : -z*B^2 ≤ fee k*(B^2-M)) :
    -z*((k:ℝ)+2)*B^2 ≤ divisor k*((k:ℝ)+1)^2*(B^2-M) := by
  rcases le_total M (B^2) with h|h
  · have hd := divisor_pos k
    exact le_trans (by rw [neg_mul,neg_mul]; exact neg_nonpos.mpr (by positivity))
      (mul_nonneg (by positivity) (sub_nonneg.mpr h))
  have ht := mul_le_mul_of_nonpos_right (sufficient hk) (sub_nonpos.mpr h)
  linarith only [ht,mul_le_mul_of_nonneg_left hf (show 0 ≤ (k:ℝ)+2 by positivity)]

theorem diagonal_score (hs : 1 ≤ s) (hu : s ≤ k+1) (ha : 0 ≤ A)
    (hc : ((s:ℝ)+1)*A ≤ (s:ℝ)*M) :
    ((k:ℝ)+2)*A ≤ ((k:ℝ)+1)*M := by
  have hl : (s:ℝ) ≤ k+1 := by exact_mod_cast hu
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) from Nat.cast_pos.mpr hs)
  linarith only [mul_le_mul_of_nonneg_right hl ha,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ (k:ℝ)+1 by positivity)]

end Trio

end Patterns.Weighted.AxisFlow
