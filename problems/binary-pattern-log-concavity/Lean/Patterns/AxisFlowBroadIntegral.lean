import Patterns.AxisFlowBroadEstimate

/-!
# A primitive for the polynomial times the Gaussian

Bound the Gaussian-weighted polynomial by 7500
plus the derivative of a nonpositive function
vanishing at zero. No Gaussian integral formula is
required.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def broadCorrection (u : ℝ) :=
  -(7500*u+1600*u^3+180*u^5+9*u^7)*bellWeight u

def broadCharge (u : ℝ) :=
  7500+(-7500+200*u^2+500/3*u^4+57*u^6+6*u^8)*bellWeight u

theorem broad_charge_deriv (u : ℝ) :
    HasDerivAt (fun t => 7500*t+broadCorrection t) (broadCharge u) u := by
  have h₁ := (hasDerivAt_id' u).const_mul (7500:ℝ)
  have h₃ := ((hasDerivAt_id' u).fun_pow 3).const_mul (1600:ℝ)
  have h₅ := ((hasDerivAt_id' u).fun_pow 5).const_mul (180:ℝ)
  have h₇ := ((hasDerivAt_id' u).fun_pow 7).const_mul (9:ℝ)
  have hd := h₁.add ((((h₁.add h₃).add h₅).add h₇).neg.mul (bell_weight_deriv u))
  convert hd using 1 <;> norm_num [broadCharge,broadCorrection] <;> ring

theorem broad_charge (u : ℝ) : broadError u ≤ broadCharge u := by
  have hw : 0 ≤ bellWeight u := (Real.exp_pos _).le
  have ht : bellWeight u ≤ 1 := by
    rw [bellWeight,Real.exp_le_one_iff]
    linarith only [sq_nonneg u]
  unfold broadError broadPolynomial broadCharge
  linarith only [ht,show 0 ≤ u^2*bellWeight u by positivity,
    show 0 ≤ u^4*bellWeight u by positivity,show 0 ≤ u^6*bellWeight u by positivity,
    show 0 ≤ u^8*bellWeight u by positivity]

theorem broad_error_continuous : Continuous broadError := by
  unfold broadError broadPolynomial bellWeight
  fun_prop

theorem broad_error_integral : (∫ u in (0:ℝ)..10, broadError u) ≤ 75000 := by
  have hc : Continuous broadCharge := by unfold broadCharge bellWeight; fun_prop
  have hi := hc.intervalIntegrable (μ:=volume) 0 10
  apply (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 10)
    (broad_error_continuous.intervalIntegrable _ _) hi (fun u _ => broad_charge u)).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => broad_charge_deriv u) hi]
  have hh : broadCorrection 10 ≤ 0 := by
    unfold broadCorrection bellWeight
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le
  rw [show broadCorrection 0=0 by norm_num [broadCorrection]]
  linarith only [hh]

end Patterns.Weighted.AxisFlow
