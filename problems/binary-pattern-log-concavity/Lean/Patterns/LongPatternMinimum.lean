import Patterns.LongPatternList
import Patterns.LongPatternScores

/-!
# An attained finite minimum for a band of scores

The list includes the reference. Its minimum is the greatest
lower bound of the literal word values as soon as the band contains
the first retained odd score. The reference need not be attained
by a word.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Joint LocalAxis Turning Set

def candidates (P K J N : ℕ) (z : ℝ) :=
  insert (reference P K z) ((fun c : Center => c.gap z) ''
    {c ∈ list P K J N | 0 < c.row z c.k})

variable {P K J N : ℕ} {z : ℝ} {S : Set ℝ} {c : Center}

theorem candidates_finite (P K J N : ℕ) (z : ℝ) : (candidates P K J N z).Finite :=
  (((list_finite P K J N).subset
    (show {c ∈ list P K J N | 0 < c.row z c.k} ⊆ list P K J N from
      fun _ hc => hc.1)).image _).insert _

theorem Retains.minimum (h : Retains P K J N z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (hz : 0 ≤ z) :
    ∃ y, IsGLB (scores P K J z) y ∧ IsLeast (candidates P K J N z) y := by
  obtain ⟨y,hy',hm⟩ := Set.exists_min_image _ id (candidates_finite P K J N z)
    ⟨reference P K z,mem_insert _ _⟩
  have hy : IsLeast (candidates P K J N z) y := ⟨hy',fun {_} he => hm _ he⟩
  have hd : y ≤ reference P K z := hy.2 (mem_insert _ _)
  refine ⟨y,⟨?_,?_⟩,hy⟩
  · rintro _ ⟨c,hc,hi,hb,rfl⟩
    rcases le_total (reference P K z) (c.gap z) with he|he
    · exact hd.trans he
    obtain ⟨d,hd',_,_,hb',hg⟩ := h.match_le hp hk hc hi hb he
    exact (hy.2 (mem_insert_of_mem _ ⟨d,⟨hd',hb'⟩,rfl⟩)).trans hg
  intro b hb
  rcases hy.1 with rfl|⟨c,⟨hc,hi⟩,rfl⟩
  · by_contra! hlt
    obtain ⟨x,hx,he⟩ := sharp hp hk hj hz hlt
    exact he.not_ge (hb hx)
  exact hb ⟨c,hc.1.1,hc.2,hi,rfl⟩

theorem compact_minimum (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hs : IsCompact S) : ∃ N, ∀ z ∈ S, z ∈ cap P K →
      ∃ y, IsGLB (scores P K J z) y ∧ IsLeast (candidates P K J N z) y := by
  obtain ⟨N,hN⟩ := compact hp hk J hs
  exact ⟨N,fun z hz ht => (hN z hz ht).minimum hp hk hj ht.1⟩

theorem global_minimum (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hj' : P < firstOddAtLeast K) : ∃ N, ∀ z ∈ cap P K,
      ∃ y, IsGLB (scores P K J z) y ∧ IsLeast (candidates P K J N z) y := by
  obtain ⟨N,hN⟩ := global hp hk J hj'
  exact ⟨N,fun z hz => (hN z hz).minimum hp hk hj hz.1⟩

end Patterns.Weighted.LongPattern
