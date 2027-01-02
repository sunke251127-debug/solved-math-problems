import Patterns.AxisFlowBroadIntegral

/-!
# Integrating the leading real model

The second moment differs from the Gaussian mass
by the upper endpoint term. The model excess is
therefore proportional to the density margin.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_model_continuous (H b : ℝ) : Continuous (broadModel H b) := by
  unfold broadModel bellModel
  fun_prop

theorem broad_model_identity (H b : ℝ) :
    (∫ u in (0:ℝ)..10, broadModel H b u) =
      (H-(b+1/10^12))*(∫ u in (0:ℝ)..10, bellModel u)-H*(10*bellModel 10) := by
  have hd (u : ℝ) : HasDerivAt (fun t => t*bellModel t) (bellModel u-u^2*bellModel u) u := by
    rw [show bellModel u-u^2*bellModel u=(1-u^2)*bellModel u by ring]
    exact bell_model_deriv u
  have hi := bell_model_continuous.intervalIntegrable (μ:=volume) 0 10
  have hj := tiny_model_continuous.intervalIntegrable (μ:=volume) 0 10
  have hh : (∫ u in (0:ℝ)..10, bellModel u-u^2*bellModel u) = 10*bellModel 10-0*bellModel 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at hh
  have he : broadModel H b =
      (fun u => H*(u^2*bellModel u)-(b+1/10^12)*bellModel u) := by
    funext u
    unfold broadModel
    ring
  rw [he,intervalIntegral.integral_sub (hj.const_mul H) (hi.const_mul (b+1/10^12)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  linarith only [congrArg (fun y => H*y) hh]

theorem broad_model_lower (hh : 0 ≤ H) (hl : b+1/10^12 ≤ H) :
    5/6*(H-(b+1/10^12))-H/10^12 ≤ ∫ u in (0:ℝ)..10, broadModel H b u := by
  have hm : 10*bellModel 10 ≤ 1/10^12 := by
    have he := circle_exp 35 (by norm_num : (↑(35:ℕ):ℝ) ≤ 10^2/2)
    unfold bellModel
    linarith only [he]
  rw [broad_model_identity]
  linarith only [mul_le_mul_of_nonneg_left bell_model_mass (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left hm hh]

end Patterns.Weighted.AxisFlow
