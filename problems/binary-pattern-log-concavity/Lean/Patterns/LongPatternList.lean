import Patterns.LongPatternCompact
import Patterns.LongPatternRigidity

/-!
# Preserving strict failures and ties in a finite list

A length bound controls the pattern length and score of every
entry at or below D. The list can therefore be obtained from the
existing finite box by restricting the center score.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Joint LocalAxis Turning Set

def list (P K J N : ℕ) := {c ∈ box P K N | c.k ≤ J}

variable {P K J N : ℕ} {z : ℝ} {c : Center}

theorem list_finite (P K J N : ℕ) : (list P K J N).Finite :=
  (box_finite P K N).subset fun _ hc => hc.1

theorem Retains.shorter (h : Retains P K J N z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hc : c.fits P K) (hi : c.k ≤ J) (hb : 0 < c.row z c.k)
    (hg : c.gap z ≤ reference P K z) (hn : N < c.n) :
    ∃ d ∈ list P K J N, d.p = c.p ∧ d.k = c.k ∧ 0 < d.row z d.k ∧
      (d.gap z < c.gap z ∨
        d.gap z = c.gap z ∧ c.gap z = reference P K z ∧ Flat P K c z) := by
  obtain ⟨m,hm,hm',hi',he⟩ := h c hc hi c.n hn hb hg
  let d := resize c m hm
  have hl : d.gap z ≤ c.gap z := he.elim le_of_lt fun hh => hh.1.le
  exact ⟨d,⟨bounded_test d hp hk hc hm' hi' (hl.trans hg),hi⟩,rfl,rfl,hi',he⟩

theorem Retains.match_le (h : Retains P K J N z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hc : c.fits P K) (hi : c.k ≤ J) (hb : 0 < c.row z c.k)
    (hg : c.gap z ≤ reference P K z) :
    ∃ d ∈ list P K J N, d.p = c.p ∧ d.k = c.k ∧ 0 < d.row z d.k ∧ d.gap z ≤ c.gap z := by
  rcases le_or_gt c.n N with hn|hn
  · exact ⟨c,⟨bounded_test c hp hk hc hn hb hg,hi⟩,rfl,rfl,hb,le_rfl⟩
  obtain ⟨d,hd,hp',hk',hb',he⟩ := h.shorter hp hk hc hi hb hg hn
  exact ⟨d,hd,hp',hk',hb',he.elim le_of_lt fun hh => hh.1.le⟩

theorem Retains.detect (h : Retains P K J N z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hi : c.k ≤ J) (hf : fails P K c z) : ∃ d ∈ list P K J N, fails P K d z := by
  obtain ⟨d,hd,_,_,hb,hg⟩ := h.match_le hp hk hf.1 hi hf.2.1 hf.2.2.le
  exact ⟨d,hd,hd.1.1,hb,hg.trans_lt hf.2.2⟩

theorem Retains.winner (h : Retains P K J N z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) (hi : c.k ≤ J) (ho : optimizer P K c z) :
    c ∈ list P K J N ∨ c.gap z = reference P K z ∧ Flat P K c z := by
  have hg := optimizer_le hp hk hz ho
  rcases le_or_gt c.n N with hn|hn
  · exact .inl ⟨bounded_test c hp hk ho.1 hn ho.2.1 hg,hi⟩
  obtain ⟨d,hd,_,_,hb,he⟩ := h.shorter hp hk ho.1 hi ho.2.1 hg hn
  exact .inr (he.resolve_left (ho.2.2.2 ⟨d,hd.1.1,hb,rfl⟩).not_gt).2

end Patterns.Weighted.LongPattern
