import Patterns.AxisFlowFarTail

/-!
# Central comparison with a varying threshold

Use the central approximation at the actual
nonnegative threshold. The final term comes from
the integrated cost of discarding a branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarCandidate.central_read (h : FarCandidate P K c z x b)
    (hw : BroadWindow c z x b m) (hu : 0 ≤ u) (hl : u ≤ 10) :
    let H := Density.profile c.p x z
    broadModel H b u-(H+1)*broadRatio c z x m^2*broadError u-farWaste c z x ≤
      pulseRead c z x (b+1/10^12) u := by
  have hh : u ≤ pulseEnd c z x := by linarith only [hl,h.data.full]
  obtain ⟨A,B,hq,_,hd⟩ := h.inner_split hw hu hh (hw.central_angle hu hl)
  have he := hw.estimate hu hl hq
  dsimp only at he ⊢
  unfold farWaste
  linarith only [far_outside_pos c x,(abs_le.mp hd).1,(abs_le.mp he).1]

theorem FarCandidate.lower_integral (h : FarCandidate P K c z x b) (hm : m ≤ 164)
    (hw : BroadWindow c z x b m) (ht : 100000 ≤ (slotsAt c:ℝ)*Density.share c.p x z) :
    let H := Density.profile c.p x z
    let q := broadRatio c z x m
    5/6*(H-(b+1/10^12))-H/10^12-(H+1)*q^2*75000-(H+1)/10^12 ≤
      ∫ u in (0:ℝ)..10, pulseRead c z x (b+1/10^12) u := by
  let H := Density.profile c.p x z
  let q := broadRatio c z x m
  let a := (H+1)*q^2
  have hh : 0 ≤ H := hw.height
  have hp : 0 ≤ a := by unfold a; positivity
  have hs : b+1/10^12 ≤ H := by unfold H; linarith only [h.margin]
  have hi := (broad_model_continuous H b).intervalIntegrable (μ:=volume) 0 10
  have hj := (broad_error_continuous.intervalIntegrable (μ:=volume) 0 10).const_mul a
  have hk : IntervalIntegrable (fun _ => farWaste c z x) volume 0 10 := intervalIntegrable_const
  have hf := h.data.center.pulse_read_cont h.data.weight (b+1/10^12)
  have hi₀ : (∫ u in (0:ℝ)..10, broadModel H b u-a*broadError u-farWaste c z x) ≤
      ∫ u in (0:ℝ)..10, pulseRead c z x (b+1/10^12) u := by
    apply intervalIntegral.integral_mono_on (by norm_num) ((hi.sub hj).sub hk)
      (hf.intervalIntegrable _ _)
    exact fun _ hu => h.central_read hw hu.1 hu.2
  rw [intervalIntegral.integral_sub (hi.sub hj) hk,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hi₀
  have hl : 10 ≤ pulseEnd c z x := by linarith only [h.data.full]
  apply le_trans _ hi₀
  change 5/6*(H-(b+1/10^12))-H/10^12-a*75000-(H+1)/10^12 ≤ _
  linarith only [broad_model_lower hh hs,mul_le_mul_of_nonneg_left broad_error_integral hp,
    mul_le_mul_of_nonneg_right hl (far_waste_pos c z x),h.waste hm hw ht]

end Patterns.Weighted.AxisFlow
