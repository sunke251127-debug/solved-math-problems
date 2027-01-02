import Patterns.SpaceDecision

/-!
The tests read the residual position code in orientation III.
They exercise both inequalities, cancellation at high degrees and
the interface with the whole score band.
-/

noncomputable section
open Patterns Patterns.Weighted Patterns.Weighted.Axis Filter Set

example : Space.lead [4,-3,0,0] = -3 ∧ Space.height [4,-3,0,0] = 5 := by decide

example : Space.Strip Slope.word5_5 0 1 := by constructor <;> decide

example : Space.position false 5 5 1 = 12 ∧ Space.center Slope.word5_5 0 1 = 66 ∧
    Space.left Slope.word5_5 0 1 = 21 ∧ Space.right Slope.word5_5 0 1 = 1 := by decide

example : Space.threshold Slope.word5_5 0 1 = 17424 ∧
    Space.pressure 5 4 Slope.word5_5 0 1 = 22050 := by decide

example : Space.lateTest 5 4 Slope.word5_5 = true := by decide +kernel

example : Space.entry 5 4 false false 5 5 1 = true ∧
    Space.entry 5 5 false false 5 5 1 = true ∧
    Space.entry 6 4 false false 6 4 1 = true ∧
    Space.entry 6 5 false false 6 5 1 = true ∧
    Space.entry 7 4 false false 7 4 1 = true ∧
    Space.entry 7 6 false false 7 6 1 = true ∧
    Space.entry 7 5 false false 7 5 1 = false := by decide +kernel

example : Slope.word5_5 ∈ Space.exactSet 5 4 9 := by
  rw [Space.exact_iff (by decide) (by decide) (by decide)]
  exact ⟨by decide,⟨by decide,by decide⟩,by decide +kernel⟩

example : Space.obstruction 7 6 7 = true := by
  rw [Space.decides (by decide) (by decide) (by decide)]
  exact Slope.fixed_failure (by decide) (by decide) (.inr (.inr (.inr ⟨rfl,.inr rfl⟩)))

example : Space.obstruction 4 4 9 = true := by rw [Space.obstruction,if_pos (by decide)]

example {P K J : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    BddAbove (LongPattern.window P K J) ↔ Space.obstruction P K J = true :=
  Space.window_bounded hp hk hj
