import Patterns

/-! Cross-length regression tests, including the three exceptional even cutoffs. -/

open Patterns.Weighted
open Patterns.Weighted.Family

-- Fixed activity against a whole activity interval, even after deleting a length prefix.
example (P K N : ℕ) (hp : 1 ≤ P) (hk : 1 ≤ K) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), P ≤ w.a+w.b ∧ w.z = u ∧
      1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧ x = w.gap false n k} =
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), P ≤ w.a+w.b ∧ w.z ≤ u ∧
      1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧ x = w.gap false n k} := by
  rw [envelope_words_fixed_sInf P hp u hu hu' K hk N, envelope_words_sInf P hp u hu hu' K hk N]

example (P K : ℕ) (hp : 1 ≤ P) (hk : 8 ≤ K) (he : K % 2 = 0) :
    (∀ (w : Family) (n k : ℕ), P ≤ w.a+w.b → w.z ≤ 1 → 1 ≤ n → 0 ≤ n →
      K ≤ k → 0 < w.words n k → scale 1 K < w.gap false n k) := by
  rw [envelope_uniform_iff P hp 1 zero_le_one le_rfl K (by omega) 0,
    envelope_even P hp 1 zero_le_one le_rfl K (by omega) he (Or.inr hk)]

example : envelope 1 le_rfl 1 zero_le_one 1 = -(2:ℝ)/3 := by
  rw [envelope_odd _ _ _ _ _ le_rfl (by decide)]
  norm_num [shortest,model,mass,scale]

example : envelope 1 le_rfl 1 zero_le_one 2 = (4:ℝ)/9 := by
  rw [envelope_eq _ _ _ _ 2 3 (by decide) (by decide) (by decide) (by decide)]
  norm_num [shortest,model,mass,scale,min_def]

example : envelope 1 le_rfl 1 zero_le_one 4 = (87:ℝ)/112 := by
  rw [envelope_eq _ _ _ _ 4 5 (by decide) (by decide) (by decide) (by decide)]
  norm_num [shortest,model,mass,scale,min_def]

example : envelope 1 le_rfl 1 zero_le_one 6 = (3464:ℝ)/3969 := by
  rw [envelope_eq _ _ _ _ 6 7 (by decide) (by decide) (by decide) (by decide)]
  norm_num [shortest,model,mass,scale,min_def]

example : envelope 1 le_rfl 1 zero_le_one 8 = (9:ℝ)/10 := by
  rw [envelope_even _ _ _ _ le_rfl _ (by decide) (by decide) (by decide)]
  norm_num [scale]

example : envelope 2 (by decide) 1 zero_le_one 2 = (3:ℝ)/4 := by
  rw [envelope_even _ _ _ _ le_rfl _ (by decide) (by decide) (by decide)]
  norm_num [scale]

-- An activity above one. Only the fixed-column infimum is asserted here.
example : sInf {x : ℝ | ∃ (v : Family 20) (k : ℕ), 1 ≤ v.a+v.b ∧ v.z = 20 ∧
    2 ≤ k ∧ x = column v.model (v.correction false) k} =
    (4:ℝ)/5*(1-4*20^3/41^2) := by
  rw [envelope_fixed_sInf 1 le_rfl 20 (by norm_num) 2 (by decide),
    envelope_eq _ _ _ _ 2 3 (by decide) (by decide) (by decide) (by decide)]
  norm_num [shortest,model,mass,scale,min_def]
