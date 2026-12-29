import Patterns.AxisFlowBellAverage

/-!
# A perturbation bound for the coefficient of degree one

Control the sum of the moving roots first.
Subtracting the root near one gives a bound
for the other root around its real value.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_var_bound (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    Density.variance p x ≤ phaseVar x := by
  have hv := Density.geom_pos (pow_pos hx p) (pow_lt_one₀ hx.le hu hp.ne')
  rw [Density.variance,phaseVar]
  exact sub_le_self _ (by positivity)

theorem SaddlePoint.bell_linear (h : SaddlePoint c z x) (hr : h.range)
    (ht : 0 ≤ t) (hl : (c.p:ℝ)*t ≤ 1) :
    ‖phaseLinear c.p x (Density.share c.p x z) t-↑(1-waveRatio (Density.share c.p x z))‖ ≤
      2*((c.p:ℝ)*t) := by
  obtain ⟨hx,hx'⟩ := h.center.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hx' h.weight
  obtain ⟨hh,hq⟩ := wave_ratio_range he hf
  have hm := (phase_geo_control hx hx' t).mul (phase_short_control (show 0 < c.p from c.hp) hx hx' t)
  have hd := (bell_shifts (show 0 < c.p from c.hp) hx hx' h.loss he hf).1
  have hw := (h.mark_variances hr).2.2.1
  have hz : ((c.p:ℝ)*t)^2 ≤ (c.p:ℝ)*t := by
    rw [sq]
    exact mul_le_of_le_one_left (by positivity) hl
  have hi : ‖phaseGeo x t*phaseShort c.p x t-1‖ ≤ (c.p:ℝ)*t := by
    linarith only [hm.2,hz,mul_le_mul_of_nonneg_left hw (sq_nonneg t),
      mul_le_mul_of_nonneg_left (bell_var_bound (show 0 < c.p from c.hp) hx hx') (sq_nonneg t)]
  rw [phaseLinear,← mul_sub_one,norm_mul,Complex.norm_of_nonneg (sub_pos.mpr hq).le]
  apply (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hh.le)).trans
  rw [phaseOne,phaseDrift]
  apply (focus_unit _ _).trans
  rw [abs_mul,abs_of_nonneg ht]
  linarith only [hi,mul_le_mul_of_nonneg_right hd ht]

end Patterns.Weighted.AxisFlow
