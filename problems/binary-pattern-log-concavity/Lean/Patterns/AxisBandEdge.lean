import Patterns.AxisBandClosed

/-!
# A single minimizing center on the failing side

The same literal finite center minimizes the whole band at the
endpoint and throughout a one-sided neighborhood. The contact
may lie at the corner of the reference or be an isolated pass.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis LongPattern LastShift CriticalOrder Filter Set Topology

variable {P K J N : ℕ} {s : Side} {a b t z : ℝ} {c : Center}

def Edge (P K J : ℕ) (s : Side) (t : ℝ) (c : Center) : Prop :=
  t ∈ LongPattern.window P K J ∧ c.k ≤ J ∧ c.b = 0 ∧ Crossing P K s t c ∧
    ∀ᶠ z in s.near t, bandBest P K J c z

theorem Edge.best (h : Edge P K J s t c) : bandBest P K J c t := by
  obtain ⟨hv,hi,_,⟨⟨hc,hb,hg⟩,_⟩,_⟩ := h
  refine ⟨hi,hc,hb,⟨c,hc,hi,hb,rfl⟩,?_⟩
  rw [hg]
  exact hv.2.1

theorem Edge.score (h : Edge P K J s t c) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    3 ≤ c.k := by
  have hc := h.2.2.2.1.1
  exact ScoreTwo.score_ge_three hp hk h.1.1 hc.1 hc.2.1 hc.2.2.le

theorem Edge.arithmetic (h : Edge P K J s t c) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    IsAlgebraic ℚ t ∧ 1 < t := by
  have hc := h.2.2.2.1.1
  exact ⟨hc.algebraic hp hk h.1.1,hc.above_one hp hk h.1.1⟩

theorem rep_best (hz : 0 ≤ z) (hb : bandBest P K J c z) :
    bandBest P K J (rep c) z := by
  refine ⟨hb.1,hb.2.1,?_,?_⟩
  · rw [rep_row c hz]
    exact hb.2.2.1
  rw [rep_gap c hz]
  exact hb.2.2.2

theorem minimizing (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hv : t ∈ LongPattern.window P K J)
    (hf : ∀ᶠ z in s.near t, z ∈ cap P K ∧ z ∉ LongPattern.window P K J) :
    ∃ c, Edge P K J s t c := by
  obtain ⟨N,hN⟩ := Ray.cap_table hp hk hj
  have hpos : ∀ᶠ z in s.near t, 0 < z :=
    (show ∀ᶠ z in 𝓝 t, 0 < z from lt_mem_nhds ht).filter_mono (s.le t)
  have hh : ∃ᶠ z in s.near t, ∃ c ∈ LongPattern.list P K J N,
      fails P K c z ∧ bandBest P K J c z :=
    (hf.mono fun z hz => minimum hz.1.1 (hN z hz.1) hz.2).frequently
  obtain ⟨c,hc,h⟩ := (frequently_exists_finite (list_finite P K J N)).mp hh
  have he := h.mono fun _ hx => hx.1
  have htie := at_edge hp hk hj ht hv hc.2 he
  have hl : ∃ᶠ z in s.near t, Ray.Wins (Ray.laws P K J N) (centerLaw c) z := by
    apply (h.and_eventually (hf.and hpos)).mono
    rintro z ⟨⟨_,hb⟩,⟨hz,_⟩,hz'⟩
    exact ((Ray.winner_iff (hN z hz) hz').mp hb).2.2
  have hw := Side.stabilize (Ray.wins_pieces (Ray.laws_finite P K J N) (centerLaw c)) ht hl
  have hi := (c.row_transfer _ ht.le one_pos).2 htie.2.1
  refine ⟨rep c,hv,hc.2,rfl,⟨rep_contact ht.le htie,?_⟩,?_⟩
  · filter_upwards [hpos,Side.stabilize (fails_pieces P K c) ht he] with z hz hx
    exact rep_fails hz.le hx
  filter_upwards [hf,hpos,hw] with z hz hz' hx
  exact rep_best hz'.le ((Ray.winner_iff (hN z hz.1) hz').mpr ⟨hc,hi,hx⟩)

end Patterns.Weighted.AxisBand
