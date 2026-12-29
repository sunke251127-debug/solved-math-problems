import Patterns.AxisFlowSlopeLine

/-!
# A linear bound on the adjacent score factor

The estimate on the product of the two distances
applies to the root of larger modulus. The bound on
the unit converts a quadratic term to a linear one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem SaddlePoint.shoulder_width (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (ht : (c.p:ℝ)*|t| ≤ 2) :
    waveSD c z x*t ≤ 6/5*saddleScale c := by
  have ha := mul_le_mul_of_nonneg_left (le_abs_self t) (Nat.cast_nonneg (α:=ℝ) c.p)
  have he := mul_le_mul_of_nonneg_left (ha.trans ht) h.unit_pos.le
  rw [← h.unit_mul]
  linarith only [mul_le_mul_of_nonneg_right he (saddle_scale_pos c).le,
    mul_le_mul_of_nonneg_right (h.unit_width hr hk).2 (saddle_scale_pos c).le,
    saddle_scale_pos c]

theorem SaddlePoint.adjacent_le (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hn : 0 ≤ t) (ht : (c.p:ℝ)*|t| ≤ 2)
    (ha : ‖A-1‖ ≤ 5*((waveSD c z x*t)^2/(slotsAt c:ℝ))) :
    saddleScale c*‖A*phaseUnit (speed c.p z x*t)-1‖ ≤ 8*(waveSD c z x*t) := by
  have hs := saddle_scale_pos c
  have hu := mul_nonneg h.sd_pos.le hn
  have hf : saddleScale c*‖A-1‖ ≤ 6*(waveSD c z x*t) := by
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_div_assoc,le_div_iff₀ (slots_pos c)] at ha
    rw [← mul_assoc,← sq,saddle_scale_sq]
    linarith only [ha,mul_le_mul_of_nonneg_right (h.shoulder_width hr hk ht) hu]
  apply (mul_le_mul_of_nonneg_left (focus_unit _ _) hs.le).trans
  rw [abs_of_nonneg (mul_nonneg h.focus_speed.le hn),mul_add,← h.drift_mul]
  linarith only [hf,hu,mul_le_mul_of_nonneg_right (h.drift_le hr hk) hu]

end Patterns.Weighted.AxisFlow
