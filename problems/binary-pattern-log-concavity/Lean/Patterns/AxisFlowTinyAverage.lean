import Patterns.AxisFlowTinyPrice

/-!
# A cubic error uniform in the width

The coefficient of t² is exact. The cubic bound uses
only the spread and root separation. No factor growing
with the width is left.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_blend (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1) (hz : x*u+y*v=0)
    (ha : ‖bellRem X u w‖ ≤ g*a) (hb : ‖bellRem Y v q‖ ≤ g*b) :
    ‖(x:ℂ)*X+y*Y-1+↑((x*w+y*q)/2:ℝ)‖ ≤ g*(x*a+y*b) := by
  have hh := norm_add_le ((x:ℂ)*bellRem X u w) ((y:ℂ)*bellRem Y v q)
  have he : (x:ℂ)*bellRem X u w+(y:ℂ)*bellRem Y v q =
      (x:ℂ)*X+y*Y-1+↑((x*w+y*q)/2:ℝ) := by
    have hs' : (x:ℂ)+y=1 := by exact_mod_cast hs
    have hz' : (x:ℂ)*u+y*v=0 := by exact_mod_cast hz
    unfold bellRem
    push_cast
    linear_combination -hs' - Complex.I*hz'
  rw [he,norm_mul,norm_mul,Complex.norm_of_nonneg hx,Complex.norm_of_nonneg hy] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ha hx,mul_le_mul_of_nonneg_left hb hy]

theorem CompactScan.tiny_average (h : CompactScan c z x) (hu : x ≤ 1/1000000000)
    (ht : 0 ≤ t) (hl : t ≤ 1) :
    let e := Density.share c.p x z
    let v := (1+waveRatio e)*(t^2*Density.spread c.p x e)
    ‖phaseLinear c.p x e t+phaseConstant c.p x e t-1+↑(v/2:ℝ)‖ ≤ t/2*v := by
  obtain ⟨hx,hx'⟩ := h.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hx' h.data.weight
  obtain ⟨hw,hq⟩ := wave_ratio_range he hf
  have hg := (outer_var_pos hx hx').le
  have hj := tiny_variance hp hx hx'
  have ha := tiny_shift hg ht (Density.variance_nonneg hp hx hx') hj
    (tiny_pair hx hu ht hl hj (phase_short_control hp hx hx' t)
      (tiny_tile hp h.small hx hu ht)) ((Density.share c.p x z-1)*saddleLoss c.p x)
  have hb := tiny_shift hg ht hg le_rfl
    (tiny_pair hx hu ht hl le_rfl (phase_geo_control hx hx' t) (tiny_free hx hu ht))
    (2*Density.share c.p x z*saddleLoss c.p x)
  have hz := phase_drift_zero he (saddleLoss c.p x)
  have hh := tiny_blend (sub_pos.mpr hq).le hw.le (by ring)
    (by linarith only [congrArg (fun a => a*t) hz]) ha hb
  have hn (a b w v : ℝ) : a*(t^2*w)+b*(t^2*v) = t^2*(a*w+b*v) := by ring
  rw [hn,phase_variance he,show t^2*((1+waveRatio (Density.share c.p x z))*
    Density.spread c.p x (Density.share c.p x z)) =
    (1+waveRatio (Density.share c.p x z))*(t^2*Density.spread c.p x (Density.share c.p x z)) by ring] at hh
  dsimp only
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_left (h.tiny_price hu) (pow_nonneg ht 3)]

end Patterns.Weighted.AxisFlow
