import Patterns.AxisFlowPulseCentral
import Patterns.AxisFlowScanAlternatives

/-!
# Where a negative one-sided integral would be required

Keep the exact extra hypotheses for each branch.
For small starting widths or very large cutoffs
only the bounded-activity alternative survives.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem CompactScan.area (h : CompactScan c z x) : pulseArea c z x 1 < 0 :=
  h.center.pulse_neg h.data.weight h.negative

theorem pulse_alternatives (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ (c : Center) (z x b : ℝ), c.fits P K ∧ PulseData c z x b ∧ pulseArea c z x b < 0 ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧
      ((b=1 ∧ boundedEntry P K c z ∧ CompactScan c z x) ∨
       (b=max (reference P K z) 0 ∧ remoteObstacle P K c z ∧
        (LongWord c → remoteLong P K c z) ∧ spaced c z x 10000000000000 3000000000000 ∧
        b+1/60 < Density.profile c.p x z)) := by
  obtain ⟨c,hs,hc,z,x,hz,ha,hx,⟨he,h⟩|⟨ho,hl,hd,hh,ht⟩⟩ := scan_alternatives hp hk hn
  · exact ⟨c,z,x,1,hs,h.data,h.area,ha,.inl ⟨rfl,he,h⟩⟩
  have hb : max (reference P K z) 0 ≤ 1 :=
    max_le (by simpa using (reference_lt P K 0 z).le) zero_le_one
  have hw := zero_lt_one.trans hz
  refine ⟨c,z,x,max (reference P K z) 0,hs,?_,hx.pulse_neg hw ht,ha,.inr ⟨rfl,ho,hl,hd,hh⟩⟩
  exact ⟨hc,hk.trans hs.2,hz,hx,le_max_right _ _,hb,
    lt_trans (by norm_num) hd.2.2,by linarith only [hh]⟩

theorem pulse_needed (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hl : P ≤ 17 ∨ Real.exp 129 ≤ (K:ℝ)) (hn : ¬AtMostTwo (valid P K)) :
    ∃ (c : Center) (z x : ℝ), c.fits P K ∧ boundedEntry P K c z ∧
      CompactScan c z x ∧ PulseData c z x 1 ∧ pulseArea c z x 1 < 0 := by
  obtain ⟨c,hc,z,x,he,h⟩ := scan_needed hp hk hl hn
  exact ⟨c,z,x,hc,he,h,h.data,h.area⟩

end Patterns.Weighted.AxisFlow
