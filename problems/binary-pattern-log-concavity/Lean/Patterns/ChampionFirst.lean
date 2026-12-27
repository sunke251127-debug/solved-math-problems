import Patterns.ChampionRoot

/-!
# Exact elimination of every permanent center on the whole axis

Each listed center crosses the reference exactly once. Compare
them at the first contact. The list then imposes just one upper
bound on the full validity set. Centers outside it still have
to be checked on the remaining interval.
-/

noncomputable section
namespace Patterns.Weighted.Champion
open Axis Joint Permanent Set

variable {P K : ℕ} {c : Center} {z t : ℝ}

theorem Root.first (h : Root P K t) (hs : Slope.Exceptional P K) (hc : Listed P K c)
    (hz : 0 ≤ z) (hl : z < t) : reference P K z < c.gap z := by
  obtain ⟨u,hu⟩ := hc.crossing
  have he : t ≤ u := le_of_not_gt fun h' => (hu.right _ h').2.2.not_ge (h.minimum hs hc)
  exact hu.left z hz (hl.trans_le he)

theorem Root.exact (h : Root P K t) (hs : Slope.Exceptional P K) (hz : 0 ≤ z) :
    (∀ c : Center, Listed P K c → reference P K z ≤ c.gap z) ↔ z ≤ t := by
  obtain ⟨v,_,he⟩ := h.witness
  constructor
  · intro hu
    have hp := (by decide : 1 ≤ 5).trans (bounds hs).1
    have hv := (crossing_iff hp (odd hs).2).mp ⟨t,he⟩
    exact le_of_not_gt fun h' => (he.right _ h').2.2.not_ge (hu v hv)
  intro hl c hc
  rcases hl.eq_or_lt with rfl|ht
  · exact h.minimum hs hc
  exact (h.first hs hc hz ht).le

theorem Root.unique (h : Root P K t) (hs : Slope.Exceptional P K) {u : ℝ} (hu : Root P K u) :
    t=u := by
  have ht : 0 ≤ t := le_trans (by norm_num) h.lower
  have hv : 0 ≤ u := le_trans (by norm_num) hu.lower
  exact le_antisymm ((hu.exact hs ht).mp fun _ hc => h.minimum hs hc)
    ((h.exact hs hv).mp fun _ hc => hu.minimum hs hc)

theorem Root.reduce (h : Root P K t) (hs : Slope.Exceptional P K) :
    z ∈ valid P K ↔ z ∈ Icc 0 t ∧
      ∀ c : Center, c.fits P K → 0 < c.row z c.k → ¬Listed P K c →
        reference P K z ≤ c.gap z := by
  obtain ⟨hp,_,hk,_⟩ := bounds hs
  constructor
  · intro hv
    have he := (valid_iff (by omega) (by omega) hv.1).mp hv
    exact ⟨⟨hv.1,(h.exact hs hv.1).mp fun c hc => he c hc.fits (hc.support hv.1)⟩,
      fun c hc hb _ => he c hc hb⟩
  rintro ⟨hz,he⟩
  apply (valid_iff (by omega) (by omega) hz.1).mpr
  intro c hc hb
  by_cases hl : Listed P K c
  · exact (h.exact hs hz.1).mpr hz.2 c hl
  exact he c hc hb hl

end Patterns.Weighted.Champion
