import Patterns.AxisFlowBroadScale

/-!
# Two bounds for the ratio of scales

The free geometric variance gives a uniform bound.
If the height is small, the speed gives a much
stronger estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactBand.window (h : CompactBand c z x m) : BroadWindow c z x 1 m := by
  obtain ⟨hx,hh⟩ := h.scan.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh h.scan.data.weight
  obtain ⟨hd,hv⟩ := tiny_floor hp hx hh he hf
  have hg := Density.spread_pos hp hx hh he hf
  refine ⟨h.scan.data,h.lower,h.free,h.speed,?_⟩
  rw [h.scan.center.total_spread h.scan.data.weight]
  linarith only [h.variance,hd,hv,mul_le_mul_of_nonneg_right h.scan.data.size hg.le]

theorem BroadWindow.width (h : BroadWindow c z x b m) : c.p ≤ m :=
  h.data.small.trans h.lower

theorem BroadWindow.speed_upper (h : BroadWindow c z x b m) :
    AxisPressure.speed c.p z x ≤ 2*(m:ℝ) := by
  have hh := speed_ceiling (show 0 < c.p from c.hp) h.data.small h.data.center.1.1 h.data.center.1.2 h.data.weight
  have hl : (54:ℝ) ≤ m := by exact_mod_cast h.lower
  linarith! only [h.free,hh,hl]

def broadRatio (c : Center) (z x : ℝ) (m : ℕ) := (m:ℝ)/waveSD c z x

theorem BroadWindow.ratio (h : BroadWindow c z x b m) :
    0 ≤ broadRatio c z x m ∧ broadRatio c z x m^2 ≤ 3/1000000 := by
  have hv := h.data.center.pulse_sd h.data.weight
  rw [broadRatio]
  refine ⟨by positivity,?_⟩
  rw [div_pow,div_le_iff₀ (by positivity)]
  linarith only [h.scale]

theorem BroadWindow.ratio_height (h : BroadWindow c z x b m) :
    (slotsAt c:ℝ)*broadRatio c z x m^2 ≤ 2916*Density.profile c.p x z := by
  have hv := h.data.center.pulse_sd h.data.weight
  rw [broadRatio,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),
    mul_assoc (2916:ℝ),h.data.profile_eq]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg m) h.speed 2) (slots_pos c).le]

theorem BroadWindow.ratio_upper (h : BroadWindow c z x b m) :
    broadRatio c z x m ≤ 1/500 := by
  by_contra! hl
  linarith only [h.ratio.2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/500) hl.le 2]

end Patterns.Weighted.AxisFlow
