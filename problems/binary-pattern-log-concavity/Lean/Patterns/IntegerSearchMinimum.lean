import Patterns.IntegerSearchTable

/-!
# Exact minimum and all minimizers at bounded scores

At a fixed weight the unbounded length search reduces to one finite
table, even to the right of the first-order root. A band containing
the first odd score needs the reference as one extra candidate.
-/

noncomputable section
namespace Patterns.Weighted.IntegerSearch
open Axis Joint LocalAxis LongPattern LastShift Set

def tested (P K J : ℕ) (U z : ℝ) :=
  insert (reference P K z) ((fun c : Center => c.gap z) ''
    {c ∈ (↑(search P K J U z) : Set Center) | 0 < c.row z c.k})

variable {P K J : ℕ} {z y U : ℝ} {c : Center}

theorem tested_finite (P K J : ℕ) (U z : ℝ) : (tested P K J U z).Finite :=
  (((search P K J U z).finite_toSet.sep _).image _).insert _

theorem tested_least (P K J : ℕ) (U z : ℝ) : ∃ y, IsLeast (tested P K J U z) y := by
  obtain ⟨y,hy,hm⟩ := Set.exists_min_image _ id (tested_finite P K J U z)
    ⟨reference P K z,mem_insert _ _⟩
  exact ⟨y,hy,fun {_} he => hm _ he⟩

theorem tested_lower (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (h : IsLeast (tested P K J U z) y) : y ∈ lowerBounds (scores P K J z) := by
  rintro _ ⟨c,hc,hi,hb,rfl⟩
  rcases le_total (reference P K z) (c.gap z) with he|he
  · exact (h.2 (mem_insert _ _)).trans he
  by_cases hx : c ∈ search P K J U z
  · exact h.2 (mem_insert_of_mem _ ⟨c,⟨hx,hb⟩,rfl⟩)
  obtain ⟨d,hd,_,_,hb',hg⟩ := improve hp hk hz hu hc hi hb he hx
  exact (h.2 (mem_insert_of_mem _ ⟨d,⟨hd,hb'⟩,rfl⟩)).trans hg.le

theorem optimal (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (hu : z ≤ U) (h : IsLeast (tested P K J U z) y) :
    IsGLB (scores P K J z) y := by
  refine ⟨tested_lower hp hk hz hu h,?_⟩
  intro b hb
  rcases h.1 with rfl|⟨d,⟨hd,hi⟩,rfl⟩
  · by_contra! hlt
    obtain ⟨x,hx,he⟩ := sharp hp hk hj hz hlt
    exact he.not_ge (hb hx)
  have hh := in_scope hd
  exact hb ⟨d,hh.1,hh.2.1,hi,rfl⟩

def Exact (P K J : ℕ) (U z : ℝ) :=
  ∃ y, IsLeast (tested P K J U z) y ∧ IsGLB (scores P K J z) y ∧
    attaining P K J z y ⊆ ↑(search P K J U z)

theorem all_weights (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (hu : z ≤ U) : Exact P K J U z := by
  obtain ⟨y,hy⟩ := tested_least P K J U z
  have hh := optimal hp hk hj hz hu hy
  exact ⟨y,hy,hh,preserve hp hk hz hu (hy.2 (mem_insert _ _)) hh.1⟩

theorem threshold (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (hu : z ≤ U) :
    z ∈ LongPattern.window P K J ↔ ∀ c ∈ search P K J U z, 0 < c.row z c.k →
      reference P K z ≤ c.gap z := by
  constructor
  · intro hv c hc hi
    have hh := in_scope hc
    exact hv.2.1 ⟨c,hh.1,hh.2.1,hi,rfl⟩
  intro h
  refine ⟨hz,optimal hp hk hj hz hu ⟨mem_insert _ _,?_⟩⟩
  rintro _ (rfl|⟨d,⟨hd,hi⟩,rfl⟩)
  · exact le_rfl
  exact h d hd hi

theorem strictly_below (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (hu : z ≤ U) (hx : z ∉ LongPattern.window P K J) :
    ∃ c ∈ search P K J U z, 0 < c.row z c.k ∧
      IsLeast (scores P K J z) (c.gap z) ∧ c.gap z < reference P K z := by
  obtain ⟨y,hy,hl,_⟩ := all_weights hp hk hj hz hu
  have he : y < reference P K z :=
    (hy.2 (mem_insert _ _)).lt_of_ne fun h => hx ⟨hz,h ▸ hl⟩
  rcases hy.1 with h|⟨d,⟨hd,hi⟩,rfl⟩
  · exact (he.ne h).elim
  have hh := in_scope hd
  exact ⟨d,hd,hi,⟨⟨d,hh.1,hh.2.1,hi,rfl⟩,hl.1⟩,he⟩

end Patterns.Weighted.IntegerSearch
