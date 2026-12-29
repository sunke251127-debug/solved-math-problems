import Patterns.AxisFlowBellGap

/-!
# A lower bound for the pressure profile at small shares

The cross term in the squared mean pays for
the geometric variance. The remaining square
covers the variance of the choice of tile.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_low_share (hp : 0 ≤ L) (hx : 0 ≤ x) (hl : x ≤ L)
    (he : 0 ≤ e) (ht : e ≤ 41/100) (hd : 0 ≤ y) (hy : y ≤ L/2)
    (hv : v ≤ (1+e)*x^2+e*(1-e^2)*y^2) :
    101/100*v ≤ (x+L/2-e*y)^2 := by
  have ha : e*y ≤ e*(L/2) := mul_le_mul_of_nonneg_left hy he
  have hb : 0 ≤ 1-e := by linarith only [ht]
  have hc : 0 ≤ e*(1-e^2) := mul_nonneg he
    (sub_nonneg.mpr (pow_le_one₀ he (by linarith only [ht])))
  have hf : e*(1+e) ≤ 58/100 := by
    linarith only [mul_le_mul ht (show 1+e ≤ 141/100 by linarith only [ht])
      (by positivity) (by norm_num)]
  have hh : 101/100*(e*(1-e^2)) ≤ (1-e)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hf hb,
      mul_le_mul_of_nonneg_left (show 59/100 ≤ 1-e by linarith only [ht]) hb,hb]
  have hs : x^2 ≤ x*L := by rw [sq]; exact mul_le_mul_of_nonneg_left hl hx
  have hw : 101/100*((1+e)*x^2) ≤ x^2+(1-e)*x*L := by
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg x),
      mul_le_mul_of_nonneg_left hs hb,sq_nonneg x]
  apply le_trans _ (pow_le_pow_left₀
    (by positivity : 0 ≤ x+(1-e)*(L/2))
    (by linarith only [ha] : x+(1-e)*(L/2) ≤ x+L/2-e*y) 2)
  linarith only [hv,hw,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hy 2) hc,
    mul_le_mul_of_nonneg_right hh (sq_nonneg (L/2))]

theorem SaddlePoint.bell_low (h : SaddlePoint c z x) (hr : h.range)
    (he : Density.share c.p x z ≤ 41/100) :
    101/100 ≤ Density.profile c.p x z := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨ha,hb⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hu h.weight
  have hg := Density.geom_pos hx hu
  have hd : saddleLoss c.p x ≤ (c.p:ℝ)/2 := by
    rw [saddleLoss,Density.cost]
    linarith only [Density.mean_nonneg (show 0 < c.p from c.hp) hx hu]
  rw [Density.profile,le_div_iff₀ (Density.spread_pos (show 0 < c.p from c.hp) hx hu ha hb),saddle_speed]
  rw [show (c.p:ℝ)/2+1+Density.geom x = 1+Density.geom x+(c.p:ℝ)/2 by ring]
  apply bell_low_share (by positivity) (by positivity) (h.geom_bound hr) ha.le he h.loss.le hd
  have ht : phaseVar x ≤ (1+Density.geom x)^2 := by
    rw [phaseVar]
    linarith only [hg]
  rw [saddle_spread,fixedSpread]
  have hh := mul_le_mul_of_nonneg_left ((bell_var_bound (show 0 < c.p from c.hp) hx hu).trans ht) ha.le
  unfold phaseVar at ht
  linarith only [ht,hh]

end Patterns.Weighted.AxisFlow
