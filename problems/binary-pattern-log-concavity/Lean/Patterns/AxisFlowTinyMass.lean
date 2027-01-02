import Patterns.AxisFlowTinyPrimitive

/-!
# Two tangent lines for the Gaussian mass

Use the tangents at exponents zero and minus one.
Their integrals on the two consecutive unit intervals
give a lower bound of 10/9.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_tangent (hl : x ≤ y) (ha : ∀ u : ℝ, a-u^2/2 ≤ b*bellModel u) :
    (y-x)*a-(y^3/3-x^3/3)/2 ≤ b*∫ u in x..y, bellModel u := by
  have hi : IntervalIntegrable (fun _ => a) volume x y := intervalIntegrable_const
  have hj := (show Continuous (fun u : ℝ => u^2/2) by fun_prop).intervalIntegrable (μ:=volume) x y
  have hh : (∫ u in x..y, a-u^2/2) ≤ ∫ u in x..y, b*bellModel u := by
    apply intervalIntegral.integral_mono_on hl (hi.sub hj)
      ((continuous_const.mul bell_model_continuous).intervalIntegrable _ _)
    exact fun u _ => ha u
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_div,integral_pow,intervalIntegral.integral_const_mul] at hh
  norm_num at hh
  linarith only [hh]

theorem tiny_mass : 10/9 ≤ ∫ u in (0:ℝ)..8, bellModel u := by
  have ha := tiny_tangent (a:=1) (b:=1) zero_le_one (fun u => by
    unfold bellModel
    linarith only [Real.add_one_le_exp (-(u^2/2))])
  have hb := tiny_tangent (a:=2) (b:=3) (by norm_num : (1:ℝ) ≤ 2) (fun u => by
    have hh := Real.add_one_le_exp (1+ -(u^2/2))
    rw [Real.exp_add] at hh
    unfold bellModel
    linarith only [hh,mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
      (Real.exp_pos (-(u^2/2))).le])
  apply le_trans _ (intervalIntegral.integral_mono_interval le_rfl (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) ≤ 8) (Filter.Eventually.of_forall fun u => (bell_weight u).1.le)
    (bell_model_continuous.intervalIntegrable _ _))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (bell_model_continuous.intervalIntegrable (μ:=volume) 0 1)
    (bell_model_continuous.intervalIntegrable 1 2)]
  linarith only [ha,hb]

end Patterns.Weighted.AxisFlow
