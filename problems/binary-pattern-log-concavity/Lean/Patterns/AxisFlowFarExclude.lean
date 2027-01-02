import Patterns.AxisFlowFarIntegral

/-!
# Only the long-word branch remains above the cutoff

The signed area must be negative by the coefficient
comparison. The two integral estimates contradict
that requirement for every short word.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.impossible (h : FarShort P K c z x b) : False := by
  have ht := h.signed_negative
  have hf := h.data.center.pulse_read_cont h.data.weight (farLevel P K z+1/10^12)
  rw [pulseArea,← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 10) (hf.intervalIntegrable 10 (pulseEnd c z x))] at ht
  linarith only [ht,h.central_positive,(abs_le.mp h.signed_tail).1,h.profile_floor]

theorem FarCandidate.must_be_long (h : FarCandidate P K c z x b) : LongWord c := by
  by_contra hs
  exact (show FarShort P K c z x b from ⟨h,hs⟩).impossible

theorem far_long_only (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ (c : Center) (z x b : ℝ), FarCandidate P K c z x b ∧ LongWord c ∧
      remoteLong P K c z ∧ pulseArea c z x (farLevel P K z) < 0 := by
  obtain ⟨c,z,x,b,h⟩ := far_needed hp hk hn
  exact ⟨c,z,x,b,h,h.must_be_long,h.long h.must_be_long,h.signed_negative⟩

end Patterns.Weighted.AxisFlow
