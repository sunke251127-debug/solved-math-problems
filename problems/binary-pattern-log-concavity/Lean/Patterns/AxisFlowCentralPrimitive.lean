import Patterns.AxisFlowCentralReadingError

/-!
# Integrating the common error polynomial

One antiderivative handles the first, third, fifth
and seventh weighted moments. The upper endpoint
has the favorable sign.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Filter MeasureTheory

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ} {f φ : ℝ → ℝ}

open scoped Real

def centralMajor (u : ℝ) := centralCost u*u*bellWeight u
def centralPrimitive (u : ℝ) := -(12*u^6+225*u^4+1815*u^2+5805)*bellWeight u

theorem central_primitive (u : ℝ) :
    HasDerivAt centralPrimitive (centralMajor u) u := by
  have ha := ((hasDerivAt_id' u).fun_pow 6).const_mul (12:ℝ)
  have hb := ((hasDerivAt_id' u).fun_pow 4).const_mul (225:ℝ)
  have hc := ((hasDerivAt_id' u).fun_pow 2).const_mul (1815:ℝ)
  have hd := ((((ha.add hb).add hc).add_const (5805:ℝ)).neg).mul (bell_weight_deriv u)
  convert hd using 1 <;> norm_num [centralPrimitive,centralMajor,centralCost] <;> ring

theorem central_major_continuous : Continuous centralMajor := by
  unfold centralMajor centralCost bellWeight
  fun_prop

theorem central_major_bound :
    (∫ u in (0:ℝ)..10, centralMajor u) ≤ 5805 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => central_primitive u) (central_major_continuous.intervalIntegrable _ _)]
  have hh : centralPrimitive 10 ≤ 0 := by
    unfold centralPrimitive bellWeight
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le
  rw [show centralPrimitive 0 = -5805 by norm_num [centralPrimitive,bellWeight]]
  linarith only [hh]

end Patterns.Weighted.AxisFlow
