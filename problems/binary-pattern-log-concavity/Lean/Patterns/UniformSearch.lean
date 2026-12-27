import Patterns.UniformCutoff
import Patterns.IntegerSearchMinimum

/-!
# One finite column set, with lengths selected at the current weight

Start with the exactly attained minimum among the previous candidates
and the reference. Every attaining word survives the new cutoff.
The same argument works with any smaller bound that covers the ties.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Axis Joint LastShift IntegerSearch Set

variable {P K J B : ℕ} {z y : ℝ}

/-- The reference and all supported values selected at this weight. -/
def valuesAt (P K J B : ℕ) (z : ℝ) :=
  insert (reference P K z) ((fun c : Center => c.gap z) ''
    {c ∈ (↑(IntegerSearch.table P K J B z) : Set Center) | 0 < c.row z c.k})

def covers (P K J B : ℕ) (z : ℝ) : Prop :=
  ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row z c.k →
    c.gap z ≤ reference P K z → c.p < B

def solves (P K J B : ℕ) (z : ℝ) : Prop :=
  ∃ y, IsLeast (valuesAt P K J B z) y ∧ IsGLB (LongPattern.scores P K J z) y ∧
    attaining P K J z y ⊆ ↑(IntegerSearch.table P K J B z)

theorem retain (hP : 1 ≤ P) (hK : 1 ≤ K) (hz : 0 ≤ z) (h : covers P K J B z)
    (he : y ≤ reference P K z) (hy : y ∈ lowerBounds (LongPattern.scores P K J z)) :
    attaining P K J z y ⊆ ↑(IntegerSearch.table P K J B z) := by
  rintro c ⟨hc,hi,hb,hg⟩
  have ht := h c hc hi hb (hg.le.trans he)
  exact table_member (c:=resize c 1 le_rfl) ⟨hc,hi,ht,rfl⟩ c.hn
    (picked hP hK hc hz he (column_lower hi hc hy) ⟨c.hn,hb,hg⟩)

theorem reduce (hP : 1 ≤ P) (hK : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (h : covers P K J B z) : solves P K J B z := by
  obtain ⟨y,hy,hg,_⟩ := all_weights hP hK hj hz le_rfl
  have hd := hy.2 (mem_insert _ _)
  have hr := retain hP hK hz h hd hg.1
  refine ⟨y,⟨?_,?_⟩,hg,hr⟩
  · rcases hy.1 with rfl|⟨d,⟨hd',hb⟩,rfl⟩
    · exact mem_insert _ _
    have hi := in_scope hd'
    exact mem_insert_of_mem _ ⟨d,⟨hr ⟨hi.1,hi.2.1,hb,rfl⟩,hb⟩,rfl⟩
  rintro _ (rfl|⟨d,⟨hd',hb⟩,rfl⟩)
  · exact hd
  have hi := table_scope hd'
  exact hg.1 ⟨d,hi.1,hi.2.1,hb,rfl⟩

theorem search (hP : 1 ≤ P) (hK : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) : solves P K J (bound P K J) z :=
  reduce hP hK hj hz (fun _ => below hP hK hz)

theorem smaller (hP : 1 ≤ P) (hK : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) : solves P K J (min (LongPattern.bound J z) (bound P K J)) z :=
  reduce hP hK hj hz (fun _ => combined hP hK hz)

theorem threshold (hP : 1 ≤ P) (hK : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) :
    z ∈ LongPattern.window P K J ↔ ∀ c ∈ IntegerSearch.table P K J (bound P K J) z, 0 < c.row z c.k →
      reference P K z ≤ c.gap z := by
  constructor
  · intro hv c hc hi
    have hh := table_scope hc
    exact hv.2.1 ⟨c,hh.1,hh.2.1,hi,rfl⟩
  intro h
  obtain ⟨y,hy,hg,_⟩ := Uniform.search hP hK hj hz
  have he : y = reference P K z := by
    refine le_antisymm (hy.2 (mem_insert _ _)) ?_
    rcases hy.1 with rfl|⟨d,⟨hd,hi⟩,rfl⟩
    · exact le_rfl
    exact h d hd hi
  exact ⟨hz,he ▸ hg⟩

end Patterns.Weighted.Uniform
