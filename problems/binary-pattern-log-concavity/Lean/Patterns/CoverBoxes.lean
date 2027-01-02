import Patterns.CoverScores
import Patterns.LocalRectangle
import Patterns.UniformCount

/-!
# Two ways to bound the scores needed for the exact minimum

A rectangle requires a bounded-length witness for each improving
comparison. A score bound allows that witness to have arbitrary
length. For scores in a fixed band the bound on pattern length
is already uniform over the whole axis.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LocalAxis Filter

variable {P K J B : ℕ} {z : ℝ} {c : Center}

theorem of_rectangle (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (h : Rectangle P K B z) (hb : B ≤ J) :
    Reduces P K J z := by
  intro c hc hs hi
  rcases lt_or_ge (reference P K z) (c.gap z) with he|he
  · exact LongPattern.sharp hp hk hj hz he
  rcases h c hc hs he with h₁|⟨d,hd,_,hu,_,hl,hg⟩
  · exact (hi.not_ge (h₁.2.trans hb)).elim
  exact ⟨_,⟨d,hd,hu.trans hb,hl,rfl⟩,hg⟩

theorem outside (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hc : c.fits P K) (hs : 0 < c.row z c.k) (he : c.gap z ≤ reference P K z)
    (hu : J < c.k → ∃ d : Center, d.fits P K ∧ d.p ≤ B ∧ d.k ≤ B ∧ d.n ≤ B ∧
      0 < d.row z d.k ∧ d.gap z < c.gap z)
    (hb : J ≤ B) (hw : Uniform.bound P K J ≤ B) :
    (c.p ≤ B ∧ c.k ≤ B) ∨
    ∃ d : Center, d.fits P K ∧ d.p ≤ B ∧ d.k ≤ B ∧ d.n ≤ B ∧
      0 < d.row z d.k ∧ d.gap z < c.gap z := by
  rcases le_or_gt c.k J with hi|hi
  · exact .inl ⟨(Uniform.below hp hk hz hc hi hs he).le.trans hw,hi.trans hb⟩
  exact .inr (hu hi)

theorem Global.pattern (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) (hc : optimizer P K c z) :
    c.p < Uniform.bound P K J ∧ c.k ≤ J := by
  have hi := (((h.2 z hz).best c).mp hc).1
  exact ⟨Uniform.below hp hk hz hc.1 hi hc.2.1 (optimizer_le hp hk hz hc),hi⟩

theorem Global.increase (h : Global P K J) {M : ℕ} (hi : J ≤ M) : Global P K M :=
  ⟨h.1.trans hi,fun z hz => (h.2 z hz).mono hi⟩

theorem global_of_boxes (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : ∀ z : ℝ, 0 ≤ z → Rectangle P K B z) : Global P K (max B (firstOddAtLeast K)) :=
  ⟨le_max_right _ _,fun z hz => of_rectangle hp hk (le_max_right _ _) hz (h z hz) (le_max_left _ _)⟩

end Patterns.Weighted.Cover
