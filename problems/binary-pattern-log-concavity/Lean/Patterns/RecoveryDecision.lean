import Patterns.RecoveryWitnesses
import Patterns.SpaceDecision

/-!
# The obstruction bit depends only on the two cutoffs

With j included, enlarging the score band cannot change its
eventual answer. The simple parameter formula therefore replaces
the bounded scan when only the Boolean answer is wanted.
-/

noncomputable section
namespace Patterns.Weighted.Recovery
open Axis Joint LocalAxis Filter Set

variable {P K J L : ℕ}

theorem closed_form (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    Space.obstruction P K J = !(returns P K) := by
  have he : Space.obstruction P K J = true ↔ ¬Good P K := by
    rw [Space.decides hp hk hj]
    refine ⟨fun ⟨c,_,hc⟩ => (fixed_iff hp hk).mp ⟨c,hc⟩,fun h => ?_⟩
    obtain ⟨c,hi,hc⟩ := witness hp hk h
    exact ⟨c,hi.trans hj,hc⟩
  rw [← returns_iff] at he
  cases ho : Space.obstruction P K J <;> cases hr : returns P K <;>
    simp [ho,hr] at he ⊢

theorem band_independent (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hl : firstOddAtLeast K ≤ L) :
    ∀ᶠ z : ℝ in atTop, z ∈ LongPattern.window P K J ↔ z ∈ LongPattern.window P K L := by
  filter_upwards [last hp hk hj,last hp hk hl] with z h₁ h₂
  exact h₁.trans h₂.symm

theorem unbounded_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ¬BddAbove (LongPattern.window P K J) ↔ Good P K := by
  rw [Space.window_bounded hp hk hj,closed_form hp hk hj,← returns_iff]
  cases returns P K <;> decide

theorem final_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    Ray.FinalTest P K ↔ (Good P K → ∀ᶠ z : ℝ in atTop, z ∈ valid P K) := by
  unfold Ray.FinalTest
  rw [fixed_iff hp hk]
  exact ⟨fun h hg => h.resolve_right (not_not.mpr hg),fun h => by
    by_cases hg : Good P K
    · exact .inl (h hg)
    exact .inr hg⟩

theorem global_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    (∃ N, Table P K N univ) ↔ DetectsBoth P K ∧
      (Good P K → ∀ᶠ z : ℝ in atTop, z ∈ valid P K) := by
  rw [Ray.global_test hp hk,final_iff hp hk]

end Patterns.Weighted.Recovery
