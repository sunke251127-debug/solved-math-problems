import Patterns.AxisFlowRadialUpper

/-!
# A uniform lower bound on the speed divided by the variance

The free part costs at most the width, and the mixture
variance costs at most the contribution (1-e)d to the
speed. This also bounds the quadratic coefficient from above.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem RadialData.var_speed (h : RadialData a b q d e) :
    radialVar a b q d e ≤ radialSpeed a d e := by
  have ha := mul_le_mul_of_nonneg_right h.narrow.le h.width_pos.le
  have hd : d^2 ≤ 1/2*d := by rw [sq]; exact mul_le_mul_of_nonneg_right h.half h.pos.le
  have he : radialMix e ≤ 2*(1-e) := by
    unfold radialMix
    linarith only [mul_le_of_le_one_left
      (sub_nonneg.mpr (pow_le_one₀ h.share.le h.lt.le (n:=2))) h.lt.le,sq_nonneg (1-e)]
  have hh := mul_le_mul he hd (sq_nonneg d)
    (mul_nonneg (by norm_num) (sub_pos.mpr h.lt).le)
  unfold radialVar radialSpeed
  linarith only [h.fixed_le,h.free_le,ha,h.width_pos,hh,h.half]

theorem RadialData.quadratic_le (h : RadialData a b q d e) :
    radialQuadratic a b q d e ≤ a*radialFixed a b q e/d := by
  have hr := sub_nonneg.mp h.rem_nn
  refine hr.trans (div_le_div_of_nonneg_right ?_ h.pos.le)
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (half_pos h.step).le) h.fixed_pos.le

theorem RadialData.fixed_floor (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b)
    (ha : 11/200 < a) (he : 1/2 < e) : 3/1000 ≤ radialFixed a b q e := by
  have ht : 11/200-1/55 ≤ a-b := sub_le_sub ha.le h.mesh
  have hv := mul_le_mul ha.le ht (by norm_num) h.width_pos.le
  change _ ≤ radialFree a b at hv
  unfold radialFixed
  linarith only [hv,h.short_var hq,mul_le_mul_of_nonneg_right he.le h.tile]

theorem RadialData.ratio_div (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b) :
    49/100 ≤ 1-radialRatio a b q d e*a/radialSpeed a d e := by
  rw [le_sub_comm,div_le_iff₀ h.speed_pos]
  linarith only [mul_le_mul_of_nonneg_right h.ratio.2.le h.width_pos.le,
    h.speed_floor hq,h.width_pos]

end Patterns.Weighted.AxisFlow
