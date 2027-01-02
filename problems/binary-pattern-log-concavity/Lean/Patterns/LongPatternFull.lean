import Patterns.LongPatternApplications
import Patterns.LongPatternContacts
import Patterns.LongPatternStable

/-!
# All scores on the first-order cap under two analytic hypotheses

A rectangle permits arbitrarily long words. Applying finite retention
at the score bound gives a literal finite minimum, uniformly on compact
subsets of the cap. Any missing optimizer must lie on a constant tail.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Joint LocalAxis Set

def FullList (P K J N : ℕ) (z : ℝ) :=
  (∃ y, IsGLB (values P K z) y ∧ IsLeast (candidates P K J N z) y) ∧
  ∀ c, optimizer P K c z → c ∈ list P K J N ∨
    c.gap z = reference P K z ∧ Flat P K c z

variable {P K J N : ℕ} {z U : ℝ} {S : Set ℝ}

theorem full_of_rectangle (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hr : Rectangle P K J z) (h : Retains P K J N z) : FullList P K J N z := by
  refine ⟨?_,fun c ho => h.winner hp hk hz (hr.winner hp hk hz ho).2 ho⟩
  obtain ⟨y,hy,hl⟩ := hr.minimum hp hk hz
  have he := hl.2 (show reference P K z ∈ reduced P K J z from .inl rfl)
  refine ⟨y,hy,?_,?_⟩
  · rcases hl.1 with hh|⟨c,hc,_,hi,hb,rfl⟩
    · exact .inl hh
    obtain ⟨d,hd,_,_,hi',hg⟩ := h.match_le hp hk hc hi hb he
    exact .inr ⟨d,⟨hd,hi'⟩,hg.antisymm (hy.1 ⟨d,hd.1.1,hi',rfl⟩)⟩
  rintro x (rfl|⟨c,⟨hc,hi⟩,rfl⟩)
  · exact he
  exact hy.1 ⟨c,hc.1.1,hi,rfl⟩

theorem full_on (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hr : ∀ z ∈ Icc 0 U, Rectangle P K J z) :
    ∃ N, ∀ z ∈ Icc 0 U, z ∈ cap P K → FullList P K J N z := by
  obtain ⟨N,hN⟩ := compact hp hk J (isCompact_Icc (a:=0) (b:=U))
  exact ⟨N,fun z hz ht => full_of_rectangle hp hk hz.1 (hr z hz) (hN z hz ht)⟩

theorem full_small (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : ScoreTail P K U)
    (hu : 16*U ≤ (max 16 ((P:ℝ)+2))^2) :
    ∃ J N, ∀ z ∈ Icc 0 U, z ∈ cap P K → FullList P K J N z := by
  obtain ⟨J,hr⟩ := small hp hk hs hu
  exact ⟨J,full_on hp hk hr⟩

theorem full (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hi : ∀ z, 1 ≤ z → Improvement P K z)
    (hs : ∀ U, 1 ≤ U → ScoreTail P K U) (U : ℝ) :
    ∃ J N, ∀ z ∈ Icc 0 U, z ∈ cap P K → FullList P K J N z := by
  obtain ⟨J,hJ⟩ := rectangles hp hk hi hs (max 1 U) (le_max_left _ _)
  refine ⟨J,full_on hp hk ?_⟩
  intro z hz
  rcases le_total z 1 with ht|ht
  · intro c hc hb hg
    exact (hg.not_gt (unit_strict hp hk ⟨hz.1,ht⟩ c hc hb)).elim
  exact hJ z ⟨ht,hz.2.trans (le_max_right _ _)⟩

theorem full_cap (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : P < firstOddAtLeast K)
    (hi : ∀ z, 1 ≤ z → Improvement P K z)
    (hs : ∀ U, 1 ≤ U → ScoreTail P K U) :
    ∃ J N, ∀ z ∈ cap P K, FullList P K J N z := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr hj
  obtain ⟨J,N,h⟩ := full hp hk hi hs t
  exact ⟨J,N,fun z hz => h z (cap_eq hp hk ht he ▸ hz) hz⟩

theorem FullList.certified (h : FullList P K J N z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) (hs : Second.positiveCases P K ∨ Second.negativeCases P K)
    (c : Center) (ho : optimizer P K c z) : c ∈ list P K J N :=
  (h.2 c ho).resolve_right fun he => he.2.excludes_certified hp hk ho.1 hz hs

end Patterns.Weighted.LongPattern
