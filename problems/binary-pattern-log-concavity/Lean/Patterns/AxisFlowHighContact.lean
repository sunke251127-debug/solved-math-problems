import Patterns.AxisFlowHighStrict

/-!
# A necessary failure of the two mean estimates

Expose the last obligation at high weight as
a statement about means in one model. The
activity, parity and boundary hypotheses are
all consequences of the original violation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem FarCandidate.bad_mean (h : FarCandidate P K c z x b) :
    ¬highMean (c.atWeight z h.data.weight.le).model c.p (usable c) (slotsAt c) (orderAt c) := by
  intro he
  have hz := h.data.weight.le
  have hl := h.must_be_long
  have hck := c.hk
  have hp := le_trans (by decide : 1 ≤ 18) h.region.1
  have hk := le_trans (by decide : 1 ≤ 1000000000000000000) h.cutoff
  obtain ⟨hr,hs,hd⟩ := slot_range c
  have hc := h.high_row
  have hh := hc.strict he
  have hg := h.obstacle.1.1.2.2.1.2.2.le
  apply hg.not_gt
  apply lt_of_le_of_lt (FiniteAxis.le_odd hp hk hz h.fits.1 (h.fits.2.trans hr) hc.odd)
  apply lt_of_le_of_lt (target_odd (div_nonneg hz (sq_nonneg _)) hr hs hd)
  rw [Center.gap]
  apply target_strict c.k (orderAt c) (long_positive c hz hl)
  rw [word_row c hz (c.k-1),word_row c hz (c.k+1),word_row c hz c.k]
  rw [show c.k-1+degreeShift c=orderAt c-1 by unfold orderAt; omega,
    show c.k-1+rowShift c=slotsAt c-1 by unfold slotsAt; omega,
    show c.k+1+degreeShift c=orderAt c+1 by unfold orderAt; omega,
    show c.k+1+rowShift c=slotsAt c+1 by unfold slotsAt; omega]
  exact hh

theorem high_obstruction (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ (Z : ℝ) (m : Model Z) (p n r s : ℕ), HighRow m p n r s ∧ ¬highMean m p n r s := by
  obtain ⟨c,z,x,b,h⟩ := far_needed hp hk hn
  exact ⟨_,_,_,_,_,_,h.high_row,h.bad_mean⟩

end Patterns.Weighted.AxisFlow
