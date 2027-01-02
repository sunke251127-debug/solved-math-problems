import Patterns.AxisFlowBellPoint

/-!
# The integral of the Gaussian error term

An elementary antiderivative avoids evaluating
the Gaussian integral itself. Only the sign
at the upper endpoint is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def bellPrimitive (u : ℝ) := -(27*u^4+237*u^2+741)*bellWeight u

theorem bell_weight_deriv (u : ℝ) :
    HasDerivAt bellWeight (bellWeight u*(-(2*u/3))) u := by
  have he := ((((hasDerivAt_id' u).fun_pow 2).div_const (3:ℝ)).neg).exp
  convert he using 1 <;> norm_num [bellWeight] <;> ring

theorem bell_primitive (u : ℝ) : HasDerivAt bellPrimitive (bellMajor u) u := by
  have ha := ((hasDerivAt_id' u).fun_pow 4).const_mul (27:ℝ)
  have hb := ((hasDerivAt_id' u).fun_pow 2).const_mul (237:ℝ)
  have hd := (((ha.add hb).add_const (741:ℝ)).neg).mul (bell_weight_deriv u)
  convert hd using 1 <;> norm_num [bellPrimitive,bellMajor,bellPoly] <;> ring

theorem bell_major_continuous : Continuous bellMajor := by
  unfold bellMajor bellPoly bellWeight
  fun_prop

theorem bell_major_bound :
    (∫ u in (0:ℝ)..10, bellMajor u) ≤ 741 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => bell_primitive u) (bell_major_continuous.intervalIntegrable _ _)]
  have hh : bellPrimitive 10 ≤ 0 := by
    unfold bellPrimitive bellWeight
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le
  rw [show bellPrimitive 0 = -741 by norm_num [bellPrimitive,bellWeight]]
  linarith only [hh]

end Patterns.Weighted.AxisFlow
