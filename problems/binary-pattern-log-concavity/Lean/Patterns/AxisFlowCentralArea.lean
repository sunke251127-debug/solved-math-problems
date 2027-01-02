import Patterns.AxisFlowCentralPrimitive

/-!
# Area between a reading and its model

An additive constant accounts for the secondary
root throughout the central interval.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Filter MeasureTheory

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ} {f φ : ℝ → ℝ}

open scoped Real

theorem central_budget_integral (hd : 0 ≤ d) :
    (∫ u in (0:ℝ)..10, d*centralMajor u+1/10^16) ≤ d*5805+1/10^15 := by
  have hi := (central_major_continuous.intervalIntegrable (μ:=volume) 0 10).const_mul d
  have hj : IntervalIntegrable (fun _ => (1:ℝ)/10^16) volume 0 10 :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left central_major_bound hd]

theorem central_area (hd : 0 ≤ d) (hf : Continuous f) (hg : Continuous φ)
    (hh : ∀ u, 0 ≤ u → u ≤ 10 → |f u-φ u| ≤ d*centralMajor u+1/10^16) :
    |(∫ u in (0:ℝ)..10, f u)-(∫ u in (0:ℝ)..10, φ u)| ≤ d*5805+1/10^15 := by
  have hs : Continuous (fun u => d*centralMajor u+1/10^16) :=
    (continuous_const.mul central_major_continuous).add continuous_const
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable 0 10) (hg.intervalIntegrable 0 10),
    ← Real.norm_eq_abs]
  apply le_trans _ (central_budget_integral hd)
  apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ (hs.intervalIntegrable 0 10)
  apply Eventually.of_forall
  intro u hu
  rw [Real.norm_eq_abs]
  exact hh u hu.1.le hu.2

end Patterns.Weighted.AxisFlow
