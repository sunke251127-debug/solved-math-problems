import Patterns.AxisFlowBellDrift

/-!
# The quadratic term of the centered equation

The two drift terms cancel with exactly their
original weights. Their second moments recover
the variance times the distance between the
unperturbed roots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.bell_average (h : SaddlePoint c z x) (hr : h.range)
    (ht : 0 ≤ t) (hl : (c.p:ℝ)*t ≤ 1) :
    let e := Density.share c.p x z
    let v := (1+waveRatio e)*(t^2*Density.spread c.p x e)
    ‖phaseLinear c.p x e t+phaseConstant c.p x e t-1+↑(v/2:ℝ)‖ ≤
      2*((c.p:ℝ)*t)*v := by
  obtain ⟨hx,hx'⟩ := h.center.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hx' h.weight
  obtain ⟨hp,hq⟩ := wave_ratio_range he hf
  obtain ⟨hd,hm⟩ := bell_shifts (show 0 < c.p from c.hp) hx hx' h.loss he hf
  have ha := h.bell_step hr ht hl (Density.variance_nonneg (show 0 < c.p from c.hp) hx hx') hd
    (bell_tile (show 0 < c.p from c.hp) hx hx' h.loss ht)
  have hb := h.bell_step hr ht hl (outer_var_pos hx hx').le hm
    (bell_free hx hx' (h.geom_bound hr) ht)
  have hz := phase_drift_zero he (saddleLoss c.p x)
  have hv := phase_variance he c.p x
  have hh := AxisFlow.bell_average (sub_pos.mpr hq).le hp.le (by ring)
    (by linarith only [congrArg (fun a => a*t) hz]) ha hb
  have hj (a b w v : ℝ) : a*(t^2*w)+b*(t^2*v) = t^2*(a*w+b*v) := by ring
  rw [hj,hv,show t^2*((1+waveRatio (Density.share c.p x z))*
    Density.spread c.p x (Density.share c.p x z)) =
    (1+waveRatio (Density.share c.p x z))*(t^2*Density.spread c.p x (Density.share c.p x z)) by ring] at hh
  exact hh

theorem SaddlePoint.bell_spread (h : SaddlePoint c z x) (hr : h.range)
    (t : ℝ) :
    (waveSD c z x*t)^2/(slotsAt c:ℝ) ≤ 3*((c.p:ℝ)*t)^2 := by
  rw [← h.standard]
  exact (mul_le_mul_of_nonneg_left (h.spread_upper hr) (sq_nonneg t)).trans_eq (by ring)

end Patterns.Weighted.AxisFlow
