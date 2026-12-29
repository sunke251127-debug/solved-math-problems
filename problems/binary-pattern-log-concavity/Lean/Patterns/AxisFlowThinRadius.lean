import Patterns.AxisFlowThinMoment

/-!
# Exponential scale of a thin share

The short-row inequality supplies the distance
from the positive radius to one. The estimate
retains the two endpoints in the second moment.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.thin_log (h : SaddlePoint c z x) (hr : h.range)
    (he : Density.share c.p x z ≤ 1/100) :
    15/4 ≤ -(c.p:ℝ)*Real.log x := by
  obtain ⟨hx,hu⟩ := h.center.1
  have ht := h.center.short hr.2.2.2.1 hr.1 (le_trans (by decide) hr.2.1)
  have hd : saddleLoss c.p x ≤ (c.p:ℝ)/2 := by
    rw [saddleLoss,Density.cost]
    linarith only [Density.mean_nonneg (show 0 < c.p from c.hp) hx hu]
  have hm := mul_le_mul he hd h.loss.le (by norm_num)
  have hg : 1/(1-x) ≤ 53/200*(c.p:ℝ) := by
    rw [show 1/(1-x)=1+Density.geom x by
      rw [Density.geom,← sub_eq_iff_eq_add,← sub_div,div_self (sub_pos.mpr hu).ne']]
    rw [AxisPressure.speed,saddle_speed] at ht
    linarith only [ht,hm]
  rw [div_le_iff₀ (sub_pos.mpr hu)] at hg
  linarith only [hg,mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos hx) (Nat.cast_nonneg c.p)]

theorem thin_margin (hh : 55 ≤ t) (hl : 15/4 ≤ -t*u) :
    3/2*t ≤ t-1+t*(t-1)*(t-2)*u^2/24 := by
  have ht : 0 < t := by linarith only [hh]
  have hm := mul_le_mul (show 54/55*t ≤ t-1 by linarith only [hh])
    (show 53/55*t ≤ t-2 by linarith only [hh]) (by positivity) (by linarith only [hh])
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 2) ht.le
  linarith only [hh,hv,mul_le_mul_of_nonneg_right hm (show 0 ≤ t*u^2 by positivity)]

theorem SaddlePoint.thin_words (h : SaddlePoint c z x) (hr : h.range)
    (he : Density.share c.p x z ≤ 1/100) :
    9/4*(c.p:ℝ)^2*x^c.p ≤ Density.words c.p x^2 := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hp : (55:ℝ) ≤ c.p := by exact_mod_cast hr.1
  have ht : 0 < thinCenter c.p x := Real.exp_pos _
  have hw := (mul_le_mul_of_nonneg_left (thin_margin hp (h.thin_log hr he)) ht.le).trans
    (thin_mass (show 0 < c.p from c.hp) hx hu)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hw 2)
  rw [mul_pow,thin_center_sq hx]
  exact le_of_eq (by ring)

end Patterns.Weighted.AxisFlow
