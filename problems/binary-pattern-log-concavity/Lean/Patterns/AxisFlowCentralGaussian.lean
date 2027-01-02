import Patterns.AxisFlowCentralMomentBounds

/-!
# Exact Gaussian integrals for the model

Integrating the first and third powers times the
Gaussian by differentiation gives the two corrections.
The main coefficient multiplies the same truncated
mass in all cases.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Filter MeasureTheory

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ} {f φ : ℝ → ℝ}

open scoped Real

theorem central_fourth_deriv (u : ℝ) :
    HasDerivAt (fun t => t^3*bellModel t) ((3*u^2-u^4)*bellModel u) u := by
  have hd := ((((hasDerivAt_id' u).fun_pow 2).div_const (2:ℝ)).neg).exp
  convert (((hasDerivAt_id' u).fun_pow 3).mul hd) using 1 <;> norm_num [bellModel] <;> ring

theorem central_gaussian_area (e a b d : ℝ) :
    (∫ u in (0:ℝ)..10, centralGaussian e a b d u) =
      thinMass e*a-bellHeight e*(10*b+1000*d)*bellModel 10 := by
  have hi := bell_model_continuous.intervalIntegrable (μ:=volume) 0 10
  have hj : IntervalIntegrable (fun u => (1-u^2)*bellModel u) volume 0 10 := by
    apply Continuous.intervalIntegrable
    unfold bellModel
    fun_prop
  have hk : IntervalIntegrable (fun u => (3*u^2-u^4)*bellModel u) volume 0 10 := by
    apply Continuous.intervalIntegrable
    unfold bellModel
    fun_prop
  have hv : (∫ u in (0:ℝ)..10, (1-u^2)*bellModel u) = 10*bellModel 10 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => bell_model_deriv u) hj,zero_mul,sub_zero]
  have hw : (∫ u in (0:ℝ)..10, (3*u^2-u^4)*bellModel u) = 10^3*bellModel 10 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => central_fourth_deriv u) hk,zero_pow (by decide : 3 ≠ 0),zero_mul,sub_zero]
  simp only [centralGaussian,thinMass]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hi.const_mul a).sub (hj.const_mul b)) (hk.const_mul d),
    intervalIntegral.integral_sub (hi.const_mul a) (hj.const_mul b)]
  simp only [intervalIntegral.integral_const_mul,hv,hw]
  ring

end Patterns.Weighted.AxisFlow
