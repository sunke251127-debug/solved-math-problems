import Patterns.AxisFlowBellPrimitive

/-!
# A lower bound on the Gaussian mass

Use the tangent to the exponential on the first
unit interval. A small integer power suffices
for the cost of the far endpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_model_continuous : Continuous bellModel := by
  unfold bellModel
  fun_prop

theorem bell_model_mass :
    5/6 ≤ ∫ u in (0:ℝ)..10, bellModel u := by
  have hd : Continuous (fun u : ℝ => 1-u^2/2) := by fun_prop
  have hh : (∫ u in (0:ℝ)..1, 1-u^2/2) ≤ ∫ u in (0:ℝ)..1, bellModel u := by
    apply intervalIntegral.integral_mono_on zero_le_one (hd.intervalIntegrable _ _)
      (bell_model_continuous.intervalIntegrable _ _)
    intro u _
    exact (show 1-u^2/2= -(u^2/2)+1 by ring).trans_le (Real.add_one_le_exp _)
  have hi : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
  have hj := (show Continuous (fun u : ℝ => u^2/2) by fun_prop).intervalIntegrable (μ:=volume) 0 1
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_div,integral_pow] at hh
  apply le_trans _ (intervalIntegral.integral_mono_interval le_rfl zero_le_one
    (by norm_num : (1:ℝ) ≤ 10) (Eventually.of_forall fun u => (bell_weight u).1.le)
    (bell_model_continuous.intervalIntegrable _ _))
  exact le_trans (by norm_num) hh

theorem bell_model_end : bellModel 10 ≤ 1/10^6 := by
  have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hh : (10:ℝ)^6 ≤ Real.exp (10^2/2) := by
    apply le_trans (by norm_num : (10:ℝ)^6 ≤ 2^20)
    apply (pow_le_pow_left₀ (by norm_num) he 20).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
  rw [bellModel,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hh

theorem bell_model_deriv (u : ℝ) :
    HasDerivAt (fun t => t*bellModel t) ((1-u^2)*bellModel u) u := by
  have hd := ((((hasDerivAt_id' u).fun_pow 2).div_const (2:ℝ)).neg).exp
  convert ((hasDerivAt_id' u).mul hd) using 1 <;> norm_num [bellModel] <;> ring

end Patterns.Weighted.AxisFlow
