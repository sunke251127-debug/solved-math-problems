import Patterns.AxisFlowAnglePowers

/-!
# Comparing slot count with total variance

A factor of the slot count can be absorbed by
the product of the profile and the variance. This
allows angular bounds uniform in the row number.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem PulseData.speed_lower (h : PulseData c z x b) : 1 ≤ speed c.p z x := by
  have hh := AxisFlow.speed_lower (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hg := Density.geom_pos h.center.1.1 h.center.1.2
  have h0 : 1 ≤ initialSpeed c.p := by unfold initialSpeed; split <;> norm_num
  exact h0.trans (by linarith! only [hh,hg])

theorem PulseData.profile_eq (h : PulseData c z x b) :
    Density.profile c.p x z*waveSD c z x^2 = (slotsAt c:ℝ)*speed c.p z x^2 := by
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp h.center.1.1 h.center.1.2 h.weight
  have hg := Density.spread_pos hp h.center.1.1 h.center.1.2 he hf
  rw [h.center.total_spread h.weight]
  change speed c.p z x^2/Density.spread c.p x (Density.share c.p x z)*
    ((slotsAt c:ℝ)*Density.spread c.p x (Density.share c.p x z)) = _
  field_simp <;> ring

theorem PulseData.absorb (h : PulseData c z x b) :
    (slotsAt c:ℝ) ≤ Density.profile c.p x z*waveSD c z x^2 := by
  rw [h.profile_eq]
  exact le_mul_of_one_le_right (slots_pos c).le (one_le_pow₀ h.speed_lower)

theorem PulseData.profile_angle (h : PulseData c z x b) (u : ℝ) :
    (slotsAt c:ℝ)*(speed c.p z x*(u/waveSD c z x))^2 = Density.profile c.p x z*u^2 := by
  have hw := h.center.pulse_sd h.weight
  rw [mul_pow,← mul_assoc,← h.profile_eq,div_pow]
  field_simp <;> ring

theorem CompactScan.height (h : CompactScan c z x) : 1 ≤ Density.profile c.p x z := by
  linarith only [h.excess]

end Patterns.Weighted.AxisFlow
