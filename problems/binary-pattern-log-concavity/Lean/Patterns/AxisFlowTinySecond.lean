import Patterns.AxisFlowTinyMass

/-!
# A lower bound on the Gaussian second moment

Integrate the derivative of u times the Gaussian.
The omitted endpoint term is smaller than one
hundredth.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_model_continuous : Continuous (fun u => u^2*bellModel u) :=
  by unfold bellModel; fun_prop

theorem tiny_second_integral : 11/10 ≤ ∫ u in (0:ℝ)..8, u^2*bellModel u := by
  have hd (u : ℝ) :
      HasDerivAt (fun t => t*bellModel t) (bellModel u-u^2*bellModel u) u := by
    rw [show bellModel u-u^2*bellModel u=(1-u^2)*bellModel u by ring]
    exact bell_model_deriv u
  have hi := bell_model_continuous.intervalIntegrable (μ:=volume) 0 8
  have hj := tiny_model_continuous.intervalIntegrable (μ:=volume) 0 8
  have hh : (∫ u in (0:ℝ)..8, bellModel u-u^2*bellModel u) = 8*bellModel 8-0*bellModel 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at hh
  have he : bellModel 8 ≤ 1/1000 := by
    exact (circle_exp 8 (by norm_num : (↑(8:ℕ):ℝ) ≤ 8^2/2)).trans (by norm_num)
  linarith only [hh,he,tiny_mass]

theorem tiny_net : 3/25 ≤ ∫ u in (0:ℝ)..8, u^2*bellModel u-tinyError u := by
  rw [intervalIntegral.integral_sub (tiny_model_continuous.intervalIntegrable _ _)
    (tiny_error_continuous.intervalIntegrable _ _)]
  linarith only [tiny_second_integral,tiny_error_integral]

end Patterns.Weighted.AxisFlow
