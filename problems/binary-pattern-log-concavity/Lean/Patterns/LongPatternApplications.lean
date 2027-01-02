import Patterns.LongPatternBound
import Patterns.LocalApplications

/-!
# Removing the fixed-score hypothesis from the rectangle theorem

The score estimate and the finite improvement at a low density
remain separate. On a small interval only the score estimate is
needed. In particular this applies throughout [1,16].
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis LocalAxis Joint Set

variable {P K J : ℕ} {U z : ℝ}

theorem rectangle_of_cut (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) (hu : z ≤ U) (hs : ScoreCut P K J z) :
    Rectangle P K (max J (bound J U)) z := by
  intro c hc hi he
  rcases le_or_gt c.k J with h|h
  · exact .inl ⟨(below hp hk hz hu hc h hi he).le.trans (le_max_right _ _),
      h.trans (le_max_left _ _)⟩
  obtain ⟨d,hd,hdp,hdk,hdn,hb,hg⟩ := hs c hc h hi
  exact .inr ⟨d,hd,hdp.trans (le_max_left _ _),hdk.trans (le_max_left _ _),
    hdn.trans (le_max_left _ _),hb,hg⟩

theorem small (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : ScoreTail P K U)
    (hu : 16*U ≤ (max 16 ((P:ℝ)+2))^2) :
    ∃ B, ∀ z ∈ Icc 0 U, Rectangle P K B z := by
  obtain ⟨J,hJ⟩ := hs.small hp hk hu
  refine ⟨max J (bound J U),?_⟩
  intro z hz
  rcases le_total z 1 with he|he
  · intro c hc hi hg
    exact (hg.not_gt (unit_strict hp hk ⟨hz.1,he⟩ c hc hi)).elim
  exact rectangle_of_cut hp hk hz.1 hz.2 (hJ z ⟨he,hz.2⟩)

theorem rectangles (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hi : ∀ z, 1 ≤ z → Improvement P K z)
    (hs : ∀ U, 1 ≤ U → ScoreTail P K U) : Rectangles P K :=
  rectangles_of_estimates hp hk hi hs fun U _ => pattern_tail hp hk U

theorem uniform_minimum (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hi : ∀ z, 1 ≤ z → Improvement P K z)
    (hs : ∀ U, 1 ≤ U → ScoreTail P K U) (U : ℝ) :
    ∃ B, ∀ z ∈ Icc 0 U,
      (∃ y, IsGLB (values P K z) y ∧ IsLeast (reduced P K B z) y) ∧
      ∀ c, optimizer P K c z → c.p ≤ B ∧ c.k ≤ B :=
  (rectangles hp hk hi hs).uniform_minimum hp hk U

end Patterns.Weighted.LongPattern
