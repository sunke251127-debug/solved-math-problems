import Patterns.AxisFlowSlopeScaleLog

/-!
# Two frequency bounds on the central interval

The smaller constant applies at the first contact, where
the activity bound gives a positive lower width independent
of the score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem SaddlePoint.scale_width (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    10^9 ≤ 440*width c.p x*saddleScale c := by
  have hp : 0 < c.p := c.hp
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h.center.1.1)
    (Nat.cast_nonneg (α:=ℝ) c.p)
  have ht : (c.p:ℝ)*(1-x) ≤ 440*saddleScale c/10^9 := by
    linarith only [hh,h.tilt hr,slope_log_score hk]
  have hw := mul_le_mul_of_nonneg_left ht (h.radial_data hr hk).width_pos.le
  rw [radial_reciprocal hp h.center.1.2] at hw
  linarith only [hw]

theorem SaddlePoint.scale_unit (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    4000000 ≤ slopeUnit c z x*saddleScale c ∧
      (z/(c.p:ℝ)^2 < 506 → 100000000 ≤ slopeUnit c z x*saddleScale c) := by
  have ht := mul_le_mul_of_nonneg_right (h.unit_width hr hk).1 (saddle_scale_pos c).le
  refine ⟨by linarith only [ht,h.scale_width hr hk],?_⟩
  intro hz
  have hl := (h.radial_front hr hk hz).1
  linarith only [ht,mul_le_mul hl.le (slope_scale_lower hk) (by norm_num)
    (h.radial_data hr hk).width_pos.le]

theorem SaddlePoint.frequency (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    (c.p:ℝ)/waveSD c z x ≤ 1/4000000 ∧
      (z/(c.p:ℝ)^2 < 506 → (c.p:ℝ)/waveSD c z x ≤ 1/100000000) := by
  have hp := Nat.cast_nonneg (α:=ℝ) c.p
  obtain ⟨hh,ht⟩ := h.scale_unit hr hk
  constructor
  · rw [div_le_iff₀ h.sd_pos,← h.unit_mul]
    linarith only [mul_le_mul_of_nonneg_right hh hp]
  intro hz
  rw [div_le_iff₀ h.sd_pos,← h.unit_mul]
  linarith only [mul_le_mul_of_nonneg_right (ht hz) hp]

end Patterns.Weighted.AxisFlow
