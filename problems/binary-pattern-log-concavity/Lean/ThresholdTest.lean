import Patterns

/-! Use the single project import. No search over an initial segment of lengths. -/

noncomputable section
open Patterns.Weighted Patterns.Weighted.Threshold

private def down (z : ℝ) (hz : 0 ≤ z) : Family z :=
  ⟨true, true, 0, 1, by decide, z, hz, le_rfl⟩

example :
    let w := down (22/5) (by norm_num)
    sInf (supported w) = -122348/60025 ∧ ∀ g ∈ supported w, -122348/60025 < g := by
  let w := down (22/5) (by norm_num)
  have a := quartic_limit w rfl rfl (by decide) le_rfl
    (by norm_num [w, down]) (by norm_num [quartic, w, down])
  have eq : boundary w.z = -122348/60025 := by norm_num [boundary, w, down]
  rw [eq] at a
  exact a

example : ∃! z : ℝ, (22/5 < z ∧ z < 9/2) ∧ step 277 z = 0 :=
  switch_exists_unique (by decide : 277 ≤ 277)

example :
    let w := down (9/2) (by norm_num)
    0 < w.words 283 3 ∧
      ∀ n, 0 < w.words n 3 → n ≠ 283 → w.gap false 283 3 < w.gap false n 3 := by
  let w := down (9/2) (by norm_num)
  apply words_unique w (j := 276) rfl rfl (by decide) (by norm_num [w, down]) le_rfl
  all_goals norm_num [w, down, step, Threshold.numerator, Threshold.left, Threshold.center, Threshold.right]

example :
    let w := down (441343602383812/100000000000000) (by norm_num)
    0 < w.words 3534123909962772 3 ∧
      ∀ n, 0 < w.words n 3 → n ≠ 3534123909962772 →
        w.gap false 3534123909962772 3 < w.gap false n 3 :=
  large_integer _ rfl rfl (by decide) rfl
