import Patterns.AxisFlowRadialSlope

/-!
# Completing the square in the profile

For the upper slope bound the term involving the fixed
variance is a concave quadratic in the profile. Replacing
that quadratic by its maximum removes the speed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem radial_square {A H : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hA : 0 ≤ A) (hb : 0 < b) (ha : A ≤ 2*a*b) :
    H*A/(d*m)-H*(b*A/d)*(H/m^2) ≤ a/(2*d) := by
  have hh := mul_nonneg hA (sq_nonneg (m-2*H*b))
  apply le_of_mul_le_mul_left _ (show 0 < 4*d*b*m^2 by positivity)
  field_simp
  linarith only [hh,mul_le_mul_of_nonneg_right ha (sq_nonneg m)]

theorem RadialData.stationary (h : RadialData a b q d e) :
    radialRatio a b q d e*radialFixed a b q e/(d*radialSpeed a d e)-
      radialRatio a b q d e*((a-b/2)*radialFixed a b q e/d)/radialVar a b q d e ≤
      a/(2*d) := by
  have hb : 0 < a-b/2 := by linarith only [h.free,h.step]
  have ha : radialFixed a b q e ≤ 2*a*(a-b/2) := by
    apply h.fixed_le.trans
    unfold radialFree
    linarith only [mul_pos h.width_pos h.step]
  have hh := radial_square (H:=radialRatio a b q d e) h.pos h.speed_pos h.fixed_pos.le hb ha
  have hm : radialRatio a b q d e/radialSpeed a d e^2 = 1/radialVar a b q d e := by
    have hv := h.variance_pos
    have hp := h.speed_pos
    unfold radialRatio
    field_simp
  rw [hm,mul_one_div] at hh
  exact hh

end Patterns.Weighted.AxisFlow
