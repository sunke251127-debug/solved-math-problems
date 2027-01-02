import Patterns.AxisFlowBroadShifts

/-!
# The inner averaged equation at the chosen scale

The same displacement bound controls the two
weighted terms. Its real error is one power
smaller than the norm error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem BroadWindow.average (h : BroadWindow c z x b m) (ht : 0 ≤ t) (hl : (m:ℝ)*t ≤ 1) :
    let e := Density.share c.p x z
    let d := (m:ℝ)*t
    let w := (1+waveRatio e)*(t^2*Density.spread c.p x e)
    let R := phaseLinear c.p x e t+phaseConstant c.p x e t-1+↑(w/2:ℝ)
    ‖R‖ ≤ 2*d*w ∧ |R.re| ≤ 4*d^2*w := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh h.data.weight
  obtain ⟨ha,hb⟩ := broad_shifts he hf (broad_loss hp hx hh h.width) ht
  exact broad_average he hf (broad_geometric hx hh h.free ht)
    (broad_truncated hp hx hh h.free h.width ht) ha hb hl

theorem BroadWindow.variance (h : BroadWindow c z x b m) (t : ℝ) :
    t^2*Density.spread c.p x (Density.share c.p x z) ≤ 9/4*((m:ℝ)*t)^2 := by
  linarith only [mul_le_mul_of_nonneg_left h.spread (sq_nonneg t)]

theorem BroadWindow.distance (h : BroadWindow c z x b m) (ht : 0 ≤ t) (hl : (m:ℝ)*t ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖A-1‖ ≤ 2*(t^2*Density.spread c.p x (Density.share c.p x z))/3 ∧
      ‖A-1‖ ≤ 3/2*((m:ℝ)*t)^2 := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh h.data.weight
  have ha := (hq.distance hp hx hh he hf
    (by linarith only [h.small_angle hl ht,(wave_ratio_range he hf).1])).1
  exact ⟨ha,by linarith only [ha,h.variance t]⟩

end Patterns.Weighted.AxisFlow
