import Patterns.AxisFlowSlopeIdentity

/-!
# The standard deviation controls the width

The upper test on the profile converts the lower bound
on the speed to a lower bound on the standard deviation,
in units of p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem SaddlePoint.unit_var (h : SaddlePoint c z x) :
    slopeUnit c z x^2 =
      radialVar (width c.p x) (1/(c.p:ℝ)) (Density.geom (x^c.p))
        (radialLoss c.p x) (Density.share c.p x z) := by
  have hp : 0 < c.p := c.hp
  rw [h.unit_sq,slopeSpread,radial_var hp,mul_div_cancel_left₀ _ (by positivity)]

theorem SaddlePoint.drift_unit (h : SaddlePoint c z x) :
    focusDrift c z x*slopeUnit c z x =
      radialSpeed (width c.p x) (radialLoss c.p x) (Density.share c.p x z) := by
  have hp : 0 < c.p := c.hp
  have hs := Real.sqrt_pos.mpr h.spread_pos
  rw [h.drift_eq,slopeUnit,speed,radial_speed hp,div_mul_div_cancel₀ hs.ne',
    mul_div_cancel_left₀ _ (by positivity)]

theorem SaddlePoint.drift_le (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) : focusDrift c z x ≤ 251/250 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [h.drift_profile]
  linarith only [h.bell_flat hr hk (h.thin_exclude hr hk).le]

theorem SaddlePoint.unit_width (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    199/100*width c.p x ≤ slopeUnit c z x ∧ slopeUnit c z x ≤ 13/25 := by
  have hd := h.radial_data hr hk
  constructor
  · have ht := mul_le_mul_of_nonneg_right (h.drift_le hr hk) h.unit_pos.le
    rw [h.drift_unit] at ht
    linarith only [ht,hd.width_pos,hd.speed_floor (h.radial_tail_bound hr hk)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [h.unit_var]
  linarith only [hd.var_bound,pow_le_pow_left₀ hd.width_pos.le hd.narrow.le 2]

theorem SaddlePoint.normalizer_le (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (m : WaveMode) :
    0 < m.normalizer c z x ∧ m.normalizer c z x ≤ 1 := by
  have hu := (h.unit_width hr hk).2
  cases m <;> simp only [WaveMode.normalizer] <;> constructor <;> linarith only [hu,h.unit_pos]

end Patterns.Weighted.AxisFlow
