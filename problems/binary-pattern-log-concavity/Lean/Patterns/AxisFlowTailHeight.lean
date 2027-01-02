import Patterns.AxisFlowTailWidth

/-!
# A uniform floor for the limiting density

Retain the difference between speed and variance
before completing the square. The resulting
lower bound converts a small absolute integral
error into a relative comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem RadialData.tail_margin (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b)
    (ha : 1/20 < a) : 9/100 ≤ radialSpeed a d e - radialVar a b q d e := by
  have hv : a^2 ≤ 9/100*a := by rw [sq]; exact mul_le_mul_of_nonneg_right h.narrow.le h.width_pos.le
  have hd : d^2 ≤ 1/2*d := by rw [sq]; exact mul_le_mul_of_nonneg_right h.half h.pos.le
  have he : radialMix e ≤ 2*(1-e) := by
    unfold radialMix
    linarith only [mul_le_of_le_one_left
      (sub_nonneg.mpr (pow_le_one₀ h.share.le h.lt.le (n:=2))) h.lt.le,sq_nonneg (1-e)]
  have hh := mul_le_mul he hd (sq_nonneg d)
    (mul_nonneg (by norm_num) (sub_pos.mpr h.lt).le)
  unfold radialVar radialSpeed
  linarith only [h.fixed_le,h.free_le,hv,ha,hq,hh,h.balance]

theorem SaddlePoint.tail_height (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hz : z/(c.p:ℝ)^2 ≤ 2000) :
    9/25 ≤ Density.profile c.p x z := by
  have hh := (h.radial_data hr hk).tail_margin (h.radial_tail_bound hr hk) (h.tail_width hr hk hz)
  rw [← h.drift_unit,← h.unit_var] at hh
  rw [← h.drift_profile]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.unit_pos)
  linarith only [hh,sq_nonneg (focusDrift c z x*slopeUnit c z x-9/50)]

end Patterns.Weighted.AxisFlow
