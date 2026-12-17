import Patterns

/-! Tests for the two sharp Hermite thresholds. -/

open Patterns.Hermite
noncomputable section

example (a : ℝ) (ha : 0 ≤ a) :
    (∀ m : ℕ, 3 ≤ m →
      value false a (m-3) * value false a (m+3) ≤ value false a m ^ 2) ↔
    (plain 7).eval a ≥ 0 :=
  (all_iff false ha).trans (threshold_test false ha).symm

example (a : ℝ) (ha : 0 ≤ a) :
    (∀ m : ℕ, 3 ≤ m →
      value true a (m-3) * value true a (m+3) ≤ value true a m ^ 2) ↔
    (adjusted 20).eval a ≥ 0 :=
  (all_iff true ha).trans (threshold_test true ha).symm

example (edge : Bool) (m : ℕ) (hm : 3 ≤ m) :
    value edge (threshold edge) (m-3)*value edge (threshold edge) (m+3) =
      value edge (threshold edge) m ^ 2 ↔ m = if edge then 20 else 7 := by
  rw [equality_iff edge le_rfl hm, and_iff_left rfl]
  rfl

example (edge : Bool) :
    0 < (Polynomial.derivative (critical edge)).eval (threshold edge) :=
  critical_deriv_pos edge ((lower_pos edge).trans (threshold_spec edge).1)

example (edge : Bool) (m : ℕ) (hm : 3 ≤ m) :
    value edge (1/2) (m-3)*value edge (1/2) (m+3) < value edge (1/2) m ^ 2 := by
  have ht := (threshold_spec edge).2.1
  have h₀ := (all_iff edge (by norm_num : (0:ℝ) ≤ 1/2)).mpr ht.le m hm
  exact lt_of_le_of_ne h₀ fun h => ht.ne ((equality_iff edge ht.le hm).mp h).2.symm
