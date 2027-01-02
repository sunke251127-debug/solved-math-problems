import Patterns.AxisFlowBroadModel

/-!
# The integrated error of the main term

Include the rational slack in the threshold.
The two endpoint losses and the common discarded
term have been kept separate from the polynomial
error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactBand.lower_integral (h : CompactBand c z x m) :
    let H := Density.profile c.p x z
    let q := broadRatio c z x m
    5/6*(H-(1+1/10^12))-H/10^12-(H+1)*q^2*75000-1/10^12 ≤
      ∫ u in (0:ℝ)..10, pulseRead c z x (1+1/10^12) u := by
  let H := Density.profile c.p x z
  let q := broadRatio c z x m
  let a := (H+1)*q^2
  have hh : 0 ≤ H := h.window.height
  have hp : 0 ≤ a := by unfold a; positivity
  have hs : 1+1/10^12 ≤ H := by unfold H; linarith only [h.scan.excess]
  have hi := (broad_model_continuous H 1).intervalIntegrable (μ:=volume) 0 10
  have hj := (broad_error_continuous.intervalIntegrable (μ:=volume) 0 10).const_mul a
  have hk : IntervalIntegrable (fun _ => broadWaste c) volume 0 10 := intervalIntegrable_const
  have hf := h.scan.center.pulse_read_cont h.scan.data.weight (1+1/10^12)
  have hm : (∫ u in (0:ℝ)..10, broadModel H 1 u-a*broadError u-broadWaste c) ≤
      ∫ u in (0:ℝ)..10, pulseRead c z x (1+1/10^12) u := by
    apply intervalIntegral.integral_mono_on (by norm_num) ((hi.sub hj).sub hk)
      (hf.intervalIntegrable _ _)
    exact fun _ hu => h.central_read hu.1 hu.2
  rw [intervalIntegral.integral_sub (hi.sub hj) hk,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hm
  have hl : 10 ≤ pulseEnd c z x := by linarith only [h.scan.data.full]
  apply le_trans _ hm
  change 5/6*(H-(1+1/10^12))-H/10^12-a*75000-1/10^12 ≤ _
  linarith only [broad_model_lower hh hs,mul_le_mul_of_nonneg_left broad_error_integral hp,
    mul_le_mul_of_nonneg_right hl (broad_waste_pos c),h.waste]

end Patterns.Weighted.AxisFlow
