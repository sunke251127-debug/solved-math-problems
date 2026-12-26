import Patterns.ScoreTwoOptimal
import Patterns.FiniteAxisFifteen

/-!
Both cutoffs use the same word rows. These tests retain the
original reference, including at zero where the infima differ.
-/

open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Patterns.Weighted.ScoreTwo

variable {P K : ℕ} {z : ℝ} {c : Center}

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hf : fails P K c z) :
    3 ≤ c.k :=
  score_ge_three hp hk hz hf.1 hf.2.1 hf.2.2.le

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hf : contact P K c z) :
    3 ≤ c.k :=
  score_ge_three hp hk hz hf.1 hf.2.1 hf.2.2.le

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (ho : optimizer P K c z) :
    3 ≤ c.k :=
  optimizer_score hp hk hz ho

example (hp : 1 ≤ P) (hz : 0 ≤ z) {v : ℝ} (h : IsGLB (values P 3 z) v) :
    IsGLB (values P 2 z) (min (3/4) v) := by
  convert glb_two hp hz h using 2
  norm_num [scale]

example : valid 1 2 = valid 1 3 := shortest_equal

example : IsGLB (values 1 2 0) (3/4) ∧ IsGLB (values 1 3 0) (4/5) := by
  have a : (0:ℝ) ∈ valid 1 2 := unit_valid le_rfl (by decide) ⟨le_rfl,zero_le_one⟩
  have b : (0:ℝ) ∈ valid 1 3 := shortest_equal ▸ a
  have h₂ := a.2
  have h₃ := b.2
  rw [reference_zero 1 (by decide : 1 ≤ 2)] at h₂
  rw [reference_zero 1 (by decide : 1 ≤ 3)] at h₃
  norm_num [scale] at h₂ h₃
  exact ⟨h₂,h₃⟩

example (hz : 0 ≤ z) : firstFails 1 2 c z ↔ firstFails 1 3 c z := shortest_first hz

example (hz : 0 ≤ z) : optimizer 1 2 c z ↔ optimizer 1 3 c z := shortest_optimizer hz

example : fails 1 3 FiniteAxis.eight (109/8) :=
  (shortest_failure (by norm_num : (0:ℝ) ≤ 109/8)).mp
    (FiniteAxis.eight_fails (Or.inl rfl) (by norm_num) (by norm_num [FiniteAxis.quintic]))

example : (6:ℝ) ∈ valid 4 2 ↔ (6:ℝ) ∈ valid 4 3 :=
  same_test (by decide) (by norm_num) (shared_from 4 (by norm_num))

-- Each cutoff gives the same verdict on both sides of the quintic root.
example : ¬boundedFailure 1 3 8 (13153526317580972003/10^18) := by
  rw [← shortest_table (by norm_num), FiniteAxis.eight_iff le_rfl (by decide) (by norm_num)]
  norm_num [FiniteAxis.quintic]

example : boundedFailure 1 2 8 (13153526317580972004/10^18) := by
  rw [shortest_table (by norm_num), FiniteAxis.eight_iff le_rfl (by decide) (by norm_num)]
  norm_num [FiniteAxis.quintic]
