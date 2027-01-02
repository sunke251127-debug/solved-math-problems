import Patterns.AxisFlowFirstSpeed

/-!
# A uniform share away from width one

The word sum starts with x. Its square dominates x^p as
soon as p is at least two. At width one the factor x
cannot be removed, and we keep its exact identity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem compact_share (hp : 2 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (ht : z ≤ 1187800) : 1/2200 ≤ Density.share p x z := by
  have h := thin_identity p hx hz
  have hw := monomer_floor (by omega : 1 ≤ p) hx hu
  have ha : x^p ≤ Density.words p x^2 :=
    (pow_le_pow_of_le_one hx.le hu.le hp).trans (pow_le_pow_left₀ hx.le hw 2)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4*z)) (sq_nonneg (Density.share p x z))
  rw [h] at hh
  have he : 1-Density.share p x z^2 ≤ 4*z*Density.share p x z^2 := by
    rw [mul_right_comm (4*z)] at hh
    exact le_of_mul_le_mul_right hh (sq_pos_of_pos (hx.trans_le hw))
  apply le_of_sq_le_sq _ (Density.share_bounds (by omega : 0 < p) hx hu hz).1.le
  linarith only [he,mul_le_mul_of_nonneg_right ht (sq_nonneg (Density.share p x z)),
    sq_nonneg (Density.share p x z)]

end Patterns.Weighted.AxisFlow
