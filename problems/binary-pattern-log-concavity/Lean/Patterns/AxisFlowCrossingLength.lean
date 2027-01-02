import Patterns.AxisFlowRemoteLong

/-!
# The alternatives after comparing long rows

A large-cutoff counterexample needs a genuinely shorter
entry when the actual width is at least four. In the
other branch the length test restricts every long exit
to the original width and a narrow range of odd indices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem compact_length (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (h : compactEntry P K c z) (hl : LongWord c) : c.p ≤ 3 := by
  have hK : 1 ≤ K := by omega
  have hc := h.1.2.2.1.1
  by_contra! hw
  exact h.1.2.2.1.2.2.le.not_gt (compact_long hp hK hc (by omega) (hk.trans hc.2)
    hl (h.1.arithmetic hp hK).2.le h.2.1.le)

theorem crossing_length (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ ∃ z, 1 < z ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧
      ((compactEntry P K c z ∧ (LongWord c → c.p ≤ 3)) ∨
       (remoteObstacle P K c z ∧ (LongWord c → remoteLong P K c z))) := by
  obtain ⟨c,hs,hc,z,hz,ha,ht⟩ := small_parameter_alternatives hp hk hn
  exact ⟨c,hs,hc,z,hz,ha,ht.imp (fun h => ⟨h,compact_length hp hk h⟩)
    (fun h => ⟨h,remote_long hp hk hc ha h⟩)⟩

theorem short_entry_needed (hp : 4 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hl : P ≤ 17 ∨ Real.exp 129 ≤ (K:ℝ)) (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ ¬LongWord c ∧ ∃ z, 1 < z ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧ compactEntry P K c z := by
  have hP : 1 ≤ P := by omega
  obtain ⟨c,hs,hc,z,hz,ha,ht⟩ := compact_entry_needed hP hk hl hn
  have hw := hp.trans hs.1
  exact ⟨c,hs,hc,fun h => by have := compact_length hP hk ht h; omega,z,hz,ha,ht⟩

end Patterns.Weighted.AxisFlow
