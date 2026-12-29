import Patterns.AxisFlowCircleBound

/-!
# A quadratic bound for the leading branch

The factor in front of the root power is controlled
by the standardized angle and the profile. There
is no separate growth in the number of slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactScan.leading_bound (h : CompactScan c z x)
    (hr : ‖A^(slotsAt c-1)‖ ≤ v) (hd : pulseGain c.p x z/2 ≤ ‖A-B‖)
    (ha : ‖A‖ ≤ 1) (ht : t^2*Density.spread c.p x (Density.share c.p x z) ≤ 3/8)
    (hq : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖pulseBranch c z x (1+1/10^12) t A B‖ ≤
      v*2*(Density.profile c.p x z*(4*(waveSD c z x*t)^2+2)) := by
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp h.center.1.1 h.center.1.2 h.data.weight
  have hl := (wave_ratio_range he hf).1
  have hh := (hq.distance hp h.center.1.1 h.center.1.2 he hf
    (by linarith only [ht,hl])).1
  have hu : (slotsAt c:ℝ)*‖A-1‖ ≤ (waveSD c z x*t)^2 := by
    have hw := mul_le_mul_of_nonneg_left hh (slots_pos c).le
    rw [mul_pow,h.center.total_spread h.data.weight]
    linarith only [hw,mul_nonneg (slots_pos c).le (norm_nonneg (A-1))]
  have hy : (slotsAt c:ℝ)*(speed c.p z x*t)^2 =
      Density.profile c.p x z*(waveSD c z x*t)^2 := by
    rw [mul_pow,mul_pow,← mul_assoc,← h.data.profile_eq]
    ring
  exact h.data.branch_bound hr hd ha (circle_center (slots_pos c) h.height
    (by norm_num) (by norm_num) ha (by linarith only [ht,hh]) hu hy)

def circleTail (u : ℝ) := (8*u^2+4)*Real.exp (-(u^2/13))

def circleOther (v : ℝ) := 12*v^2*Real.exp (-(v^2/10))

end Patterns.Weighted.AxisFlow
