import Patterns.AxisFlowWideMargin

/-!
# A width ceiling depending only on the score cutoff

For arbitrary starting parameters and arbitrary weights,
long words at or below the reference have bounded width.
The bound uses the first retained odd score, independently
of the actual score and of the candidate activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {P K k r s i j p n : ℕ} {c : Center} {x z e : ℝ}

theorem long_width (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hl : LongWord c) (hz : 0 ≤ z) (hg : c.gap z ≤ reference P K z) :
    c.p < 32*(firstOddAtLeast K+1) := by
  have hj := firstOddAtLeast_pos K hK
  by_contra! hp
  have hw : 49 ≤ c.p := by omega
  rcases Nat.mod_two_eq_zero_or_one (slotsAt c) with he|ho
  · exact hg.not_gt ((FiniteAxis.le_flat hc.2 P z).trans_lt (long_even hw hl he hz))
  have h₄ : 4 ≤ c.p := by omega
  have hm := only_first hP hK hc h₄ hl ho hz hg (by omega)
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hh := large_odd h₄ hl (by omega) ho hz
  exact hg.not_gt ((FiniteAxis.le_odd hP hK hz hc.1 (hc.2.trans hr) ho).trans_lt hh)

theorem width_strict (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hw : 32*(firstOddAtLeast K+1) ≤ c.p) (hl : LongWord c) (hz : 0 ≤ z) :
    reference P K z < c.gap z :=
  lt_of_not_ge fun hg => hw.not_gt (long_width hP hK hc hl hz hg)

theorem long_remainder (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 49 ≤ c.p) (hl : LongWord c) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference P K z) :
    c.p=P ∧ P < 32*(firstOddAtLeast K+1) ∧ slotsAt c%2=1 ∧
    3*P*(slotsAt c-firstOddAtLeast K) < 4*(slotsAt c+2) ∧
    (slotsAt c=firstOddAtLeast K ∨ usable c < 2*orderAt c*(slotsAt c+2)) := by
  have he := (hc.1.eq_or_lt.resolve_right fun hw =>
    hg.not_gt (wider_strict hP hK hc hw hp hl hz)).symm
  have ho := (Nat.mod_two_eq_zero_or_one (slotsAt c)).resolve_left fun he =>
    hg.not_gt ((FiniteAxis.le_flat hc.2 P z).trans_lt (long_even hp hl he hz))
  have h₄ : 4 ≤ c.p := by omega
  have ht := index_cap hP hK hc h₄ hl ho hz hg
  have hw := long_width hP hK hc hl hz hg
  rw [he] at ht hw
  exact ⟨he,hw,ho,ht,(index_window hP hK hc h₄ hl ho hz hg).2⟩

end Patterns.Weighted.AxisFlow
