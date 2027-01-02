import Patterns.IntegerSearchMinimum

/-!
# Passing from a score band to all scores

The exact condition only compares each omitted score with the
finite table minimum. A rectangle, or the two separate estimates
which supply it, gives a sufficient condition uniform in the weight.
-/

noncomputable section
namespace Patterns.Weighted.IntegerSearch
open Axis Joint LocalAxis LongPattern LastShift Set

def Higher (P K J : ℕ) (z y : ℝ) :=
  ∀ c : Center, c.fits P K → J < c.k → 0 < c.row z c.k → y < c.gap z

def Solves (P K J : ℕ) (U z : ℝ) :=
  ∃ y, IsLeast (tested P K J U z) y ∧ IsGLB (values P K z) y ∧
    ∀ c, optimizer P K c z → c ∈ search P K J U z

variable {P K J : ℕ} {z y U : ℝ} {c : Center}

theorem full_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (hy : IsLeast (tested P K J U z) y) :
    Solves P K J U z ↔ Higher P K J z y := by
  have hh := tested_lower hp hk hz hu hy
  constructor
  · rintro ⟨x,hx,hg,ho⟩ d hd hl hi
    have he := hx.unique hy
    subst x
    have hm : d.gap z ∈ values P K z := ⟨d,hd,hi,rfl⟩
    refine (hg.1 hm).lt_of_ne ?_
    intro h
    have hr : optimizer P K d z := ⟨hd,hi,hm,h ▸ hg.1⟩
    exact hl.not_ge (in_scope (ho d hr)).2.1
  intro hs
  have hl : y ∈ lowerBounds (values P K z) := by
    rintro _ ⟨d,hd,hi,rfl⟩
    rcases le_or_gt d.k J with h|h
    · exact hh ⟨d,hd,h,hi,rfl⟩
    exact (hs d hd h hi).le
  have hg : IsGLB (values P K z) y := by
    refine ⟨hl,?_⟩
    intro b hb
    rcases hy.1 with rfl|⟨d,⟨hd,hi⟩,rfl⟩
    · by_contra! he
      obtain ⟨x,hx,h'⟩ := value_lt hp hk hz he
      exact h'.not_ge (hb hx)
    exact hb ⟨d,(in_scope hd).1,hi,rfl⟩
  refine ⟨y,hy,hg,?_⟩
  intro c ho
  have he := ho.2.2.isGLB.unique hg
  have hi : c.k ≤ J := le_of_not_gt fun h' => (hs c ho.1 h' ho.2.1).ne he.symm
  exact preserve hp hk hz hu (hy.2 (mem_insert _ _)) hh ⟨ho.1,hi,ho.2.1,he⟩

theorem of_rectangle (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (hr : Rectangle P K J z) : Solves P K J U z := by
  obtain ⟨y,hy⟩ := tested_least P K J U z
  apply (full_iff hp hk hz hu hy).mpr
  intro c hc hi hb
  rcases lt_or_ge (reference P K z) (c.gap z) with he|he
  · exact (hy.2 (mem_insert _ _)).trans_lt he
  rcases hr c hc hb he with hh|⟨d,hd,_,hl,_,hi',ht⟩
  · exact (hi.not_ge hh.2).elim
  exact (tested_lower hp hk hz hu hy ⟨d,hd,hl,hi',rfl⟩).trans_lt ht

theorem of_cut (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (hs : ScoreCut P K J z) : Solves P K J U z := by
  obtain ⟨y,hy⟩ := tested_least P K J U z
  apply (full_iff hp hk hz hu hy).mpr
  intro c hc hi hb
  obtain ⟨d,hd,_,hl,_,hi',ht⟩ := hs c hc hi hb
  exact (tested_lower hp hk hz hu hy ⟨d,hd,hl,hi',rfl⟩).trans_lt ht

theorem of_small (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : ScoreTail P K U)
    (hu : 16*U ≤ (max 16 ((P:ℝ)+2))^2) :
    ∃ J, ∀ z ∈ Icc 0 U, Solves P K J U z := by
  obtain ⟨J,hJ⟩ := small hp hk hs hu
  exact ⟨J,fun z hz => of_rectangle hp hk hz.1 hz.2 (hJ z hz)⟩

theorem of_estimates (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hi : ∀ z, 1 ≤ z → Improvement P K z)
    (hs : ∀ U, 1 ≤ U → ScoreTail P K U) (U : ℝ) :
    ∃ J, ∀ z ∈ Icc 0 U, Solves P K J U z := by
  obtain ⟨J,hJ⟩ := rectangles hp hk hi hs (max 1 U) (le_max_left _ _)
  refine ⟨J,fun z hz => of_rectangle hp hk hz.1 hz.2 ?_⟩
  rcases le_or_gt z 1 with he|he
  · intro c hc hb hg
    exact (hg.not_gt (unit_strict hp hk ⟨hz.1,he⟩ c hc hb)).elim
  exact hJ z ⟨he.le,hz.2.trans (le_max_right _ _)⟩

end Patterns.Weighted.IntegerSearch
