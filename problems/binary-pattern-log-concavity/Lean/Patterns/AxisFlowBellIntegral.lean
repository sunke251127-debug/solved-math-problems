import Patterns.AxisFlowBellModel

/-!
# The signed model integrated without any quadrature

Integrating the derivative of the angle times
the Gaussian leaves the mass and one endpoint
term. The estimate is one-sided above the
candidate value.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_target_continuous (q g e : ℝ) : Continuous (bellTarget q g e) := by
  unfold bellTarget bellModel
  fun_prop

theorem bell_target_integral (q g e : ℝ) :
    (∫ u in (0:ℝ)..10, bellTarget q g e u) =
      bellHeight e*(g-q)*(∫ u in (0:ℝ)..10, bellModel u)-
      bellHeight e*g*(10*bellModel 10) := by
  have hh : bellTarget q g e = fun u =>
      bellHeight e*(g-q)*bellModel u-bellHeight e*g*((1-u^2)*bellModel u) := by
    funext u
    unfold bellTarget
    ring
  have hj : IntervalIntegrable (fun u => (1-u^2)*bellModel u) volume 0 10 := by
    apply Continuous.intervalIntegrable
    unfold bellModel
    fun_prop
  have hd : (∫ u in (0:ℝ)..10, (1-u^2)*bellModel u) = 10*bellModel 10 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => bell_model_deriv u) hj,zero_mul,sub_zero]
  have hi := (bell_model_continuous.intervalIntegrable (μ:=volume) 0 10).const_mul
    (bellHeight e*(g-q))
  rw [hh,intervalIntegral.integral_sub hi (hj.const_mul (bellHeight e*g)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hd]

theorem bell_target_lower (he : 1/4 ≤ e) (hf : e < 1) (hq : 0 ≤ q) (hg : q ≤ g) :
    25/48*(g-q)-g/100000 ≤ ∫ u in (0:ℝ)..10, bellTarget q g e u := by
  rw [bell_target_integral]
  have hp : 5/8 ≤ bellHeight e ∧ bellHeight e ≤ 1 := by
    rw [bell_height (by linarith only [he]) hf]
    constructor <;> linarith only [he,hf]
  have hv := hq.trans hg
  have hh := sub_nonneg.mpr hg
  have hr := mul_le_mul hp.1 bell_model_mass (by norm_num) (by linarith only [hp.1])
  have hl := (mul_le_of_le_one_left (bell_weight 10).1.le hp.2).trans bell_model_end
  linarith only [mul_le_mul_of_nonneg_right hr hh,mul_le_mul_of_nonneg_right hl hv]

end Patterns.Weighted.AxisFlow
