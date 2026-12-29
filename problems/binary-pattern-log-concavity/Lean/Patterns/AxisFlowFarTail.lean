import Patterns.AxisFlowFarSplit

/-!
# A tail bound in units of the height plus one

Both of the uniform errors are integrated over
the full arc. The main root contributes the
Gaussian tail only on the inner part.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarCandidate.read (h : FarCandidate P K c z x b) (hm : m ≤ 164)
    (hw : BroadWindow c z x b m) (hu : 0 ≤ u) (hh : u ≤ pulseEnd c z x) :
    |pulseRead c z x (b+1/10^12) u| ≤
      (Density.profile c.p x z+1)*broadTail u+farWaste c z x := by
  rcases le_total (1/20) ((m:ℝ)*(u/waveSD c z x)) with hl|hl
  · have hp := add_nonneg hw.height zero_le_one
    have hn : 0 ≤ broadTail u := by unfold broadTail bellWeight; positivity
    unfold farWaste
    exact (h.outside_read hm hu hh hl).trans ((le_add_of_nonneg_right
      (far_inside_pos c z x)).trans (le_add_of_nonneg_left (mul_nonneg hp hn)))
  obtain ⟨A,B,hq,hd,he⟩ := h.inner_split hw hu hh hl
  have hi := (Complex.abs_re_le_norm _).trans (hw.leading hu hl hq hd)
  rw [abs_le]
  rw [abs_le] at he hi
  unfold farWaste
  constructor <;> linarith only [he.1,he.2,hi.1,hi.2,far_outside_pos c x]

theorem FarCandidate.tail (h : FarCandidate P K c z x b) (hm : m ≤ 164)
    (hw : BroadWindow c z x b m) (hs : 100000 ≤ (slotsAt c:ℝ)*Density.share c.p x z) :
    |(∫ u in (10:ℝ)..pulseEnd c z x, pulseRead c z x (b+1/10^12) u)| ≤
      (Density.profile c.p x z+1)/10^9 := by
  have hh := add_nonneg hw.height zero_le_one
  have hv : 10 ≤ pulseEnd c z x := by linarith only [h.data.full]
  have hc : Continuous (fun u => (Density.profile c.p x z+1)*broadCap u+farWaste c z x) :=
    (continuous_const.mul broad_cap_continuous).add continuous_const
  have htotal : (∫ u in (10:ℝ)..pulseEnd c z x, (Density.profile c.p x z+1)*broadCap u+farWaste c z x) ≤
      (Density.profile c.p x z+1)/10^9 := by
    have hi : IntervalIntegrable (fun u => (Density.profile c.p x z+1)*broadCap u)
        volume 10 (pulseEnd c z x) :=
      (continuous_const.mul broad_cap_continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul]
    linarith only [h.waste hm hw hs,far_waste_pos c z x,hw.height,
      mul_le_mul_of_nonneg_left (broad_integral hv) hh]
  rw [← Real.norm_eq_abs]
  apply le_trans _ htotal
  apply intervalIntegral.norm_integral_le_of_norm_le hv _
    (hc.intervalIntegrable 10 (pulseEnd c z x))
  apply Filter.Eventually.of_forall
  intro u ht
  rw [Real.norm_eq_abs]
  apply (h.read hm hw (by linarith only [ht.1]) ht.2).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (broad_cap ht.1.le) hh) le_rfl

theorem FarCandidate.center_budget (h : FarCandidate P K c z x b) (hm : m ≤ 164)
    (hw : BroadWindow c z x b m) (hs : 100000 ≤ (slotsAt c:ℝ)*Density.share c.p x z) :
    (∫ u in (0:ℝ)..10, pulseRead c z x (b+1/10^12) u) < (Density.profile c.p x z+1)/10^9 := by
  have ht := h.negative
  have hf := h.data.center.pulse_read_cont h.data.weight (b+1/10^12)
  rw [pulseArea,← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 10) (hf.intervalIntegrable 10 (pulseEnd c z x))] at ht
  linarith only [ht,(abs_le.mp (h.tail hm hw hs)).1]

end Patterns.Weighted.AxisFlow
