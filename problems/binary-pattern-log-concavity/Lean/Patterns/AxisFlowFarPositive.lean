import Patterns.AxisFlowFarCenter

/-!
# Positivity of the signed central integral

The profile margin against 1.341 is uniform,
while the integrated error scales with the
squared ratio of the window to the deviation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.central_positive (h : FarShort P K c z x b) :
    (Density.profile c.p x z+1)/100 ≤
      ∫ u in (0:ℝ)..10, pulseRead c z x (farLevel P K z+1/10^12) u := by
  let H := Density.profile c.p x z
  let a := 5*((H+1)*broadRatio c z x 164^2)
  have hh : 0 ≤ H := h.band.height
  have hp : 0 ≤ a := by unfold a; positivity
  have hs : 1341/1000+1/10^12 ≤ H := by unfold H; linarith only [h.profile_floor]
  have hi := (broad_model_continuous H (1341/1000)).intervalIntegrable (μ:=volume) 0 10
  have hj := (broad_error_continuous.intervalIntegrable (μ:=volume) 0 10).const_mul a
  have hf := h.data.center.pulse_read_cont h.data.weight (farLevel P K z+1/10^12)
  have hm : (∫ u in (0:ℝ)..10, broadModel H (1341/1000) u-a*broadError u) ≤
      ∫ u in (0:ℝ)..10, pulseRead c z x (farLevel P K z+1/10^12) u := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hi.sub hj) (hf.intervalIntegrable _ _)
    exact fun _ hu => h.comparison hu.1 hu.2
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul] at hm
  have ht : a ≤ 15/10^13*(H+1) := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left h.ratio_sq (add_nonneg hh zero_le_one)]
  apply le_trans _ hm
  change (H+1)/100 ≤ _
  have hv : 143/100 ≤ H := h.profile_floor
  linarith only [broad_model_lower hh hs,mul_le_mul_of_nonneg_left broad_error_integral hp,ht,hv]

end Patterns.Weighted.AxisFlow
