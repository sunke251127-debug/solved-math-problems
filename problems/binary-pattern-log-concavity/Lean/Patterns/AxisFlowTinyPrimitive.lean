import Patterns.AxisFlowTinyCentral
import Patterns.AxisFlowBellModel

/-!
# An elementary integral for the full central error

The error uses only a constant and odd powers times
the Gaussian weight. Its primitive at zero accounts
for 1605/2000 of the total budget.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

def tinyPrimitive (u : ℝ) :=
  (44*u-(48*u^4+519*u^2+1605)*bellWeight u)/2000

theorem tiny_deriv (u : ℝ) : HasDerivAt tinyPrimitive (tinyError u) u := by
  have ha := ((hasDerivAt_id' u).fun_pow 4).const_mul (48:ℝ)
  have hb := ((hasDerivAt_id' u).fun_pow 2).const_mul (519:ℝ)
  have hc := ((ha.add hb).add_const (1605:ℝ)).mul (bell_weight_deriv u)
  have hd := ((((hasDerivAt_id' u).const_mul (44:ℝ)).sub hc).div_const (2000:ℝ))
  convert hd using 1 <;> norm_num [tinyPrimitive,tinyError] <;> ring

theorem tiny_error_continuous : Continuous tinyError := by
  unfold tinyError bellWeight
  fun_prop

theorem tiny_error_integral :
    (∫ u in (0:ℝ)..8, tinyError u) ≤ 1957/2000 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => tiny_deriv u) (tiny_error_continuous.intervalIntegrable _ _)]
  have hh : tinyPrimitive 8 ≤ 352/2000 := by
    unfold tinyPrimitive
    linarith only [show 0 < bellWeight 8 from Real.exp_pos _]
  rw [show tinyPrimitive 0 = -1605/2000 by norm_num [tinyPrimitive,bellWeight]]
  linarith only [hh]

end Patterns.Weighted.AxisFlow
