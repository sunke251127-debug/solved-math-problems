import Patterns.AxisFlowBroadSize

/-!
# Controlling the spread and displacements

The width bounds the centered tile lengths and both
phase shifts. Keep the free variance separate so that
the secondary root can be estimated by a different
argument when its weight is small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_loss (hp : 0 < p) (hx : 0 < x) (hh : x < 1) (hw : p ≤ m) :
    |saddleLoss p x| ≤ (m:ℝ)/2 := by
  have hl : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hu : (p:ℝ) ≤ m := by exact_mod_cast hw
  rw [abs_le,saddleLoss,Density.cost]
  constructor <;> linarith only [hl,hu,Density.mean_nonneg hp hx hh,Density.mean_midpoint hp hx hh]

theorem broad_free (hx : 0 < x) (hh : x < 1) (hf : 1+Density.geom x ≤ (m:ℝ)) :
    phaseVar x ≤ (m:ℝ)^2 := by
  have hg := Density.geom_pos hx hh
  rw [phaseVar]
  linarith only [pow_le_pow_left₀ (by positivity) hf 2,hg]

theorem broad_spread (hp : 0 < p) (hx : 0 < x) (hh : x < 1) (hw : p ≤ m)
    (he : 0 < e) (hf : e < 1) :
    Density.spread p x e ≤ 2*phaseVar x+e*(m:ℝ)^2/4 := by
  have hd := pow_le_pow_left₀ (abs_nonneg _) (broad_loss hp hx hh hw) 2
  rw [sq_abs] at hd
  have hj := mul_le_of_le_one_left (Density.variance_nonneg hp hx hh) hf.le
  have hl : e*(1-e^2) ≤ e := by linarith only [pow_nonneg he.le 3]
  have hq := tiny_variance hp hx hh
  rw [saddle_spread,fixedSpread]
  unfold phaseVar at hq ⊢
  linarith only [hj,hq,mul_le_mul hl hd (sq_nonneg _) he.le]

theorem BroadWindow.spread (h : BroadWindow c z x b m) :
    Density.spread c.p x (Density.share c.p x z) ≤ 9/4*(m:ℝ)^2 := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh h.data.weight
  linarith only [broad_spread hp hx hh h.width he hf,broad_free hx hh h.free,
    mul_le_mul_of_nonneg_right hf.le (sq_nonneg (m:ℝ))]

theorem BroadWindow.small_angle (h : BroadWindow c z x b m) (hl : (m:ℝ)*t ≤ 1/20) (ht : 0 ≤ t) :
    t^2*Density.spread c.p x (Density.share c.p x z) ≤ 1/100 := by
  linarith only [mul_le_mul_of_nonneg_left h.spread (sq_nonneg t),
    pow_le_pow_left₀ (by positivity) hl 2]

end Patterns.Weighted.AxisFlow
