import Patterns.AxisFlowBellProduct

/-!
# The two possible displacements of a tilted step

Neither mean shift exceeds the width. The
geometric factor always occurs, for both an
ordinary tile and a dimer.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_shifts (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (hd : 0 < saddleLoss p x) (he : 0 < e) (hf : e < 1) :
    |(e-1)*saddleLoss p x| ≤ (p:ℝ) ∧ |2*e*saddleLoss p x| ≤ (p:ℝ) := by
  have hh : 2*saddleLoss p x ≤ (p:ℝ) := by
    rw [saddleLoss,Density.cost]
    linarith only [Density.mean_nonneg hp hx hu]
  have ht := mul_le_of_le_one_left hd.le hf.le
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf.le) hd.le),
    abs_of_pos (by positivity : 0 < 2*e*saddleLoss p x)]
  constructor <;> linarith only [ht,hh,hd,mul_pos he hd]

theorem SaddlePoint.bell_step (h : SaddlePoint c z x) (hr : h.range)
    (ht : 0 ≤ t) (hl : (c.p:ℝ)*t ≤ 1)
    (hv : 0 ≤ v) (hm : |u| ≤ (c.p:ℝ))
    (hh : ‖X-1+↑(t^2*v/2:ℝ)‖ ≤ ((c.p:ℝ)*t)*(t^2*v)) :
    ‖bellRem (phaseDrift (phaseGeo x t*X) t u) (u*t) (t^2*(phaseVar x+v+u^2))‖ ≤
      2*((c.p:ℝ)*t)*(t^2*(phaseVar x+v+u^2)) := by
  obtain ⟨hx,hx'⟩ := h.center.1
  have hp := outer_var_pos hx hx'
  have hg := phase_geo_control hx hx' t
  have hy : ‖phaseGeo x t-1‖ ≤ (c.p:ℝ)*t/2 := by
    have hw := (h.mark_variances hr).2.2.1
    have hs : ((c.p:ℝ)*t)^2 ≤ (c.p:ℝ)*t := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) hl
    linarith only [hg.2,hs,mul_le_mul_of_nonneg_left hw (sq_nonneg t)]
  have ha := bell_product (by positivity) (by positivity) (by positivity) hh
    (bell_free hx hx' (h.geom_bound hr) ht) hg.1 hy
  have hb : |u*t| ≤ (c.p:ℝ)*t := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right hm ht
  rw [phaseDrift,mul_comm (phaseGeo x t) X,
    show t^2*(phaseVar x+v+u^2)=t^2*v+t^2*phaseVar x+(u*t)^2 by ring]
  exact bell_turn (by positivity) hb ha

end Patterns.Weighted.AxisFlow
