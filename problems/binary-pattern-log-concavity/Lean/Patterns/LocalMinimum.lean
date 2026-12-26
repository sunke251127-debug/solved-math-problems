import Patterns.LocalRectangle
import Patterns.ContactField

/-!
# Exact reduction to a minimum over bounded columns

For each individual weight the reduced set has a least element.
The reference is included only in the reduced set. The original
literal gaps need not attain it. Word lengths are still unrestricted.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def reduced (P K B : ℕ) (z : ℝ) :=
  insert (reference P K z) {y | ∃ c : Center, c.fits P K ∧ c.p ≤ B ∧ c.k ≤ B ∧
     0 < c.row z c.k ∧ y = c.gap z}

variable {P K B : ℕ} {z : ℝ}

theorem Rectangle.decided (h : Rectangle P K B z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) : Decided P K z :=
  h.cover.decided hp hk hz (box_finite _ _ _) (fun _ hc => hc.1)

theorem Rectangle.minimum (h : Rectangle P K B z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) : ∃ y, IsGLB (values P K z) y ∧ IsLeast (reduced P K B z) y := by
  rcases h.decided hp hk hz with hv|⟨c,hc⟩
  · refine ⟨_,hv.2,.inl rfl,?_⟩
    rintro y (rfl|⟨d,hd,_,_,hi,rfl⟩)
    · exact le_rfl
    exact hv.2.1 ⟨d,hd,hi,rfl⟩
  obtain ⟨hl,hs⟩ := h.winner hp hk hz hc
  refine ⟨_,hc.2.2.isGLB,.inr ⟨c,hc.1,hl,hs,hc.2.1,rfl⟩,?_⟩
  rintro y (rfl|⟨d,hd,_,_,hi,rfl⟩)
  · exact optimizer_le hp hk hz hc
  exact hc.2.2.2 ⟨d,hd,hi,rfl⟩

theorem Rectangle.exact (h : Rectangle P K B z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) : BddBelow (values P K z) ∧
    IsLeast (reduced P K B z) (sInf (values P K z)) := by
  obtain ⟨y,hy,hl⟩ := h.minimum hp hk hz
  rw [hy.csInf_eq (values_nonempty hp hk hz)]
  exact ⟨⟨y,hy.1⟩,hl⟩

theorem Rectangles.decided (h : Rectangles P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) : Decided P K z := by
  rcases le_total z 1 with he|he
  · exact .inl (unit_valid hp hk ⟨hz,he⟩)
  obtain ⟨_,hb⟩ := h z he
  exact (hb z ⟨he,le_rfl⟩).decided hp hk hz

theorem Rectangles.uniform_minimum (h : Rectangles P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (U : ℝ) : ∃ B, ∀ z ∈ Icc 0 U,
      (∃ y, IsGLB (values P K z) y ∧ IsLeast (reduced P K B z) y) ∧
      ∀ c, optimizer P K c z → c.p ≤ B ∧ c.k ≤ B := by
  obtain ⟨B,hB⟩ := h (max 1 U) (le_max_left _ _)
  refine ⟨B,?_⟩
  intro z hz
  have hr : Rectangle P K B z := by
    rcases le_total z 1 with he|he
    · intro c hc hi hg
      exact (hg.not_gt (unit_strict hp hk ⟨hz.1,he⟩ c hc hi)).elim
    exact hB z ⟨he,hz.2.trans (le_max_right _ _)⟩
  exact ⟨hr.minimum hp hk hz.1,fun _ hc => hr.winner hp hk hz.1 hc⟩

end Patterns.Weighted.LocalAxis
