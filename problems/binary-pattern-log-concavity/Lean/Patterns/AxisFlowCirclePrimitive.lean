import Patterns.AxisFlowCircleExp

/-!
# Integrating the leading tail

A single elementary primitive dominates the
quadratic error beyond sixteen standard deviations.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

def circleCap (u : ℝ) := (120/13*u^2-60)*Real.exp (-(u^2/13))
def circlePrimitive (u : ℝ) := -60*u*Real.exp (-(u^2/13))

theorem circle_derivative (u : ℝ) : HasDerivAt circlePrimitive (circleCap u) u := by
  have ha := ((hasDerivAt_id' u).fun_pow 2).div_const (13:ℝ)
  have hd := ((hasDerivAt_id' u).const_mul (-60:ℝ)).mul ha.neg.exp
  convert hd using 1 <;> norm_num [circlePrimitive,circleCap] <;> ring

theorem circle_cap (hu : 16 ≤ u) : circleTail u ≤ circleCap u := by
  unfold circleTail circleCap
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hu 2]

theorem circle_cap_continuous : Continuous circleCap := by
  unfold circleCap
  fun_prop

theorem circle_leading_total (hv : 16 ≤ v) :
    (∫ u in (16:ℝ)..v, circleCap u) ≤ 1/100000 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => circle_derivative u) (circle_cap_continuous.intervalIntegrable _ _)]
  have hh : 0 ≤ v := by linarith only [hv]
  unfold circlePrimitive
  linarith only [circle_exp_start,mul_nonneg hh (Real.exp_pos (-(v^2/13))).le]

end Patterns.Weighted.AxisFlow
