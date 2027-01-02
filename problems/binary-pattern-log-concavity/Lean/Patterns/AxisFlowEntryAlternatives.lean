import Patterns.AxisFlowEntryRegions

/-!
# Combining the weight and length bounds

In the first alternative both coordinates are
bounded. In the second a long word has to use
the initial pattern width and a nearby odd index.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem entry_alternatives (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ ∃ z, 1 < z ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧
      ((z < 1187800 ∧ boundedEntry P K c z) ∨
       (remoteObstacle P K c z ∧ (LongWord c → remoteLong P K c z))) := by
  obtain ⟨c,hs,hc,z,hz,ha,ht⟩ := localized_witness hp hk hn
  have hw : c.p ≤ 54 := by omega
  refine ⟨c,hs,hw,z,hz,ha,?_⟩
  rcases ht with ⟨h,hb⟩|h
  · exact Or.inl ⟨hb,bounded_entry hp hk hw h⟩
  have ho := remote_obstacle hp hk hc ha.le h
  exact Or.inr ⟨ho,remote_long hp hk hw ha ho⟩

theorem localized_entry (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hl : P ≤ 17 ∨ Real.exp 129 ≤ (K:ℝ)) (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ c.n < 163*c.k ∧
      ∃ z, 1 < z ∧ z < 1187800 ∧ boundedEntry P K c z := by
  obtain ⟨c,hs,hc,z,hz,_,⟨hb,h⟩|⟨h,_⟩⟩ := entry_alternatives hp hk hn
  · exact ⟨c,hs,hc,h.2.2.2,z,hz,hb,h⟩
  rcases hl with hh|hh
  · have := h.2.1.1
    omega
  exact ((remote_cutoff h.2.1).not_ge hh).elim

end Patterns.Weighted.AxisFlow
