import Patterns.AxisFlowCompactTotal

/-!
# A single integral at a possible third component

In the compact branch the limiting ratio is strictly
greater than one. In the remote branch the reference
can be very small. Keep its actual value for the
integral test, rounding negative values up to zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem remote_scan (hk : 1000000000000000000 ≤ K) (hc : c.p ≤ 54)
    (hz : 1 < z) (h : remoteObstacle P K c z) :
    ∃ x, SaddleAt c z x ∧ spaced c z x 10000000000000 3000000000000 ∧
      max (reference P K z) 0+1/60 < Density.profile c.p x z ∧
      testAt c z x (max (reference P K z) 0) < 0 := by
  have hw := zero_lt_one.trans hz
  have he := h.1.1.2.2.1.2.2
  obtain ⟨x,hx,hh⟩ := h.2.2.2.2
  have hs := h.1.1.2.2.1.1
  have ht := remote_quadratic (hs.1.trans hc) hk hs.2 h.2.1
  have hg := h.1.2.2.1.le.trans (by norm_num : (137:ℝ)/1000 ≤ 1)
  refine ⟨x,hx,hx.eighteen h.2.2.1 hc (hk.trans hs.2) hw ht hg,?_,?_⟩
  · rw [← he]
    rcases le_total (c.gap z) 0 with ha|ha
    · rw [max_eq_right ha]
      linarith only [compact_density (show 0 < c.p from c.hp) hc hx.1.1 hx.1.2 hw]
    rwa [max_eq_left ha]
  apply hx.test_neg (hk.trans h.1.1.2.2.1.1.2) hw h.1.1.rows.2.1 (le_max_right _ _)
  · exact max_le (by simpa using (reference_lt P K 0 z).le) zero_le_one
  exact he.le.trans (le_max_left _ _)

theorem scan_alternatives (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ ∃ z x, 1 < z ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧ SaddleAt c z x ∧
      ((boundedEntry P K c z ∧ CompactScan c z x) ∨
       (remoteObstacle P K c z ∧ (LongWord c → remoteLong P K c z) ∧
        spaced c z x 10000000000000 3000000000000 ∧
        max (reference P K z) 0+1/60 < Density.profile c.p x z ∧
        testAt c z x (max (reference P K z) 0) < 0)) := by
  obtain ⟨c,hs,hc,z,hz,ha,⟨ht,hb⟩|⟨hr,hl⟩⟩ := entry_alternatives hp hk hn
  · obtain ⟨x,hx⟩ := compact_scan hk hc hz ht hb
    exact ⟨c,hs,hc,z,x,hz,ha,hx.center,.inl ⟨hb,hx⟩⟩⟩
  obtain ⟨x,hx,hb,hh,hv⟩ := remote_scan hk hc hz hr
  exact ⟨c,hs,hc,z,x,hz,ha,hx,.inr ⟨hr,hl,hb,hh,hv⟩⟩

theorem scan_needed (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hl : P ≤ 17 ∨ Real.exp 129 ≤ (K:ℝ)) (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z x, boundedEntry P K c z ∧ CompactScan c z x := by
  obtain ⟨c,hs,hc,_,z,hz,ht,hb⟩ := localized_entry hp hk hl hn
  obtain ⟨x,hx⟩ := compact_scan hk hc hz ht hb
  exact ⟨c,hs,z,x,hb,hx⟩

end Patterns.Weighted.AxisFlow
