import Patterns.BulkTail

/-!
# Finite tests for all failures and for the global value

High scores are strictly above the reference even at invalid weights.
This locates every failure or contact in the score and pattern rectangle.
The much smaller per-column search is used to decide validity.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Weighted Weighted.Axis Weighted.LocalAxis Weighted.IntegerSearch Set

variable {P K J : ℕ} {z U : ℝ}

theorem locate (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : Tail P K J U)
    (hr : Region P K ∨ U ≤ Peak.improved P) (hz : z ∈ Icc 0 U)
    {c : Center} (hc : c.fits P K) (hb : 0 < c.row z c.k) (he : c.gap z ≤ reference P K z) :
    c.k ≤ J ∧ c.p < LongPattern.bound J U := by
  have hi : c.k ≤ J := le_of_not_gt fun h => he.not_gt (higher hp hk hs hr hz c hc h hb)
  exact ⟨hi,LongPattern.below hp hk hz.1 hz.2 hc hi hb he⟩

theorem finite_test (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : Tail P K J U)
    (hr : Region P K ∨ U ≤ Peak.improved P) (hz : z ∈ Icc 0 U) :
    z ∈ valid P K ↔ ∀ c ∈ search P K J U z, 0 < c.row z c.k →
      reference P K z ≤ c.gap z := by
  constructor
  · intro hv c hc hi
    exact hv.2.1 ⟨c,(in_scope hc).1,hi,rfl⟩
  intro ht
  obtain ⟨y,hy,hl,_⟩ := solve hp hk hs hr hz
  have hm : IsLeast (tested P K J U z) (reference P K z) := by
    refine ⟨mem_insert _ _,?_⟩
    rintro _ (rfl|⟨c,⟨hc,hi⟩,rfl⟩)
    · exact le_rfl
    exact ht c hc hi
  exact ⟨hz.1,(hy.unique hm) ▸ hl⟩

theorem all_on_cap (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : Tail P K J U)
    (hr : Region P K ∨ U ≤ Peak.improved P) :
    ∃ B N, ∀ z ∈ Icc 0 U, z ∈ cap P K → LastShift.AllScores P K B N z := by
  let B := max J (LongPattern.bound J U)
  have hb : ∀ z ∈ Icc 0 U, Rectangle P K B z := by
    intro z hz c hc hi he
    have hh := locate hp hk hs hr hz hc hi he
    exact .inl ⟨hh.2.le.trans (le_max_right _ _),hh.1.trans (le_max_left _ _)⟩
  obtain ⟨N,hN⟩ := LongPattern.full_on hp hk hb
  exact ⟨B,N,fun z hz hu => LastShift.full_list hp hk hz.1 (hN z hz hu)⟩

end Patterns.Density.Barrier
