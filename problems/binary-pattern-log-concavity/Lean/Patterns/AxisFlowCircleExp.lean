import Patterns.AxisFlowCircleWhole

/-!
# Numerical estimates for the two tails

The exponential bounds use only a lower bound at
one, multiplication of exponentials and the tangent
line at zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem circle_exp (n : ℕ) (hv : (n:ℝ) ≤ v) : Real.exp (-v) ≤ 1/(27/10)^n := by
  have hh : (27:ℝ)/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hm := pow_le_pow_left₀ (by norm_num) hh n
  rw [← Real.exp_nat_mul,mul_one] at hm
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (hm.trans (Real.exp_le_exp.mpr hv))

theorem circle_exp_start :
    960*Real.exp (-((16:ℝ)^2/13)) ≤ 1/100000 := by
  have hh := circle_exp 19 (by norm_num : (↑(19:ℕ):ℝ) ≤ (16:ℝ)^2/13)
  linarith only [hh]

theorem circle_exp_scale (hv : 34 < v) : v ≤ Real.exp (v^2/60) := by
  have hp : 0 < v := by linarith only [hv]
  have hs : 1+v/4 ≤ Real.exp (v^2/120) := by
    linarith only [Real.add_one_le_exp (v^2/120),mul_le_mul_of_nonneg_right hv.le hp.le,hp]
  have hh := pow_le_pow_left₀ (by positivity) hs 2
  rw [sq (Real.exp _),← Real.exp_add,show v^2/120+v^2/120=v^2/60 by ring] at hh
  linarith only [hh,sq_nonneg (1-v/4)]

theorem circle_other_total (hv : 34 < v) :
    v*π*circleOther v ≤ 1/10^20 := by
  have hp : 0 < v := by linarith only [hv]
  have hh := pow_le_pow_left₀ hp.le (circle_exp_scale hv) 3
  rw [← Real.exp_nat_mul] at hh
  have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(v^2/10))).le
  rw [← Real.exp_add,show (↑(3:ℕ):ℝ)*(v^2/60)+ -(v^2/10)= -(v^2/20) by
    push_cast; ring] at hm
  have he := circle_exp 57 (v:=v^2/20) (by
    push_cast
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 34) hv.le 2])
  unfold circleOther
  linarith only [hm,he,mul_le_mul_of_nonneg_right Real.pi_lt_four.le
    (show 0 ≤ v^3*Real.exp (-(v^2/10)) by positivity)]

end Patterns.Weighted.AxisFlow
