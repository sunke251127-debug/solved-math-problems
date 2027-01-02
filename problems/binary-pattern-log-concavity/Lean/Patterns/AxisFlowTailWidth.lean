import Patterns.AxisFlowTailPower

/-!
# Usable width and the frequency scale

The lower bound on the width improves the
normalization of all central integral errors. It
depends on the actual score and width only.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem SaddlePoint.tail_width (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hz : z/(c.p:ℝ)^2 ≤ 2000) :
    1/20 < width c.p x := by
  by_contra! hh
  have hx := pow_pos h.center.1.1 (c.p-2)
  linarith only [h.radial_activity_bound hr hk,tail_front_power hr.1 h.center.1.1 h.center.1.2 hh,
    mul_le_mul_of_nonneg_right hz hx.le,hx]

theorem SaddlePoint.tail_frequency (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hz : z/(c.p:ℝ)^2 ≤ 2000) :
    (c.p:ℝ)/waveSD c z x ≤ 1/90000000 := by
  have hl := h.tail_width hr hk hz
  have hm : 9/100 ≤ slopeUnit c z x := by linarith only [(h.unit_width hr hk).1,hl]
  have hh := mul_le_mul hm (slope_scale_lower hk) (by norm_num) h.unit_pos.le
  rw [div_le_iff₀ h.sd_pos,← h.unit_mul]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg c.p)]

end Patterns.Weighted.AxisFlow
