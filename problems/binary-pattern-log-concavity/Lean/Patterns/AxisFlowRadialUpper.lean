import Patterns.AxisFlowRadialRemainder

/-!
# Upper bound on the predicted slope

The loss is at least 0.41. The mixture part of the
remainder therefore costs at most a constant multiple
of the full variance, uniformly in the ordinary fraction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem RadialData.rem_le (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b) :
    radialRemainder a b q d e ≤ 27/500*radialVar a b q d e := by
  have ht := (h.tile_le.trans h.free_le).trans (pow_le_pow_left₀ h.width_pos.le h.narrow.le 2)
  have hv : radialMix e*d^2 ≤ radialVar a b q d e :=
    le_add_of_nonneg_left h.fixed_pos.le
  have hw := mul_le_mul hv ht h.tile h.variance_pos.le
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) h.loss_floor.le 2) h.variance_pos.le
  have hd := h.pos
  apply le_of_mul_le_mul_left _ (show 0 < 2*d^2 by positivity)
  linarith only [radial_remainder hd a b q e,h.rem_tail hq,hw,hh,h.variance_pos]

theorem RadialData.slope_upper (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b) :
    radialSlope a b q d e < 33/200 := by
  have hh : radialRatio a b q d e*radialRemainder a b q d e/radialVar a b q d e < 11/200 := by
    rw [div_lt_iff₀ h.variance_pos]
    linarith only [mul_le_mul h.ratio.2.le (h.rem_le hq) h.rem_nn (by norm_num),h.variance_pos]
  have ha : a/(2*d) < 11/100 := by
    rw [div_lt_iff₀ (mul_pos (by norm_num) h.pos)]
    linarith only [h.narrow,h.loss_floor]
  unfold radialRemainder at hh
  rw [mul_sub,sub_div] at hh
  unfold radialSlope
  linarith only [hh,ha,h.stationary]

end Patterns.Weighted.AxisFlow
