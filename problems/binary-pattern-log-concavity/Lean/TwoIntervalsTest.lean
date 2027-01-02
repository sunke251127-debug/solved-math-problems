import Patterns.TwoIntervals
open Patterns.TwoIntervals Set

-- The active row at 2 has derivative 1. The other row has a smaller root.
private def gap (i : Bool) (x : ℝ) : ℝ := x - (if i then 2 else 1)

private theorem continuous_gap (i : Bool) : Continuous (gap i) :=
  continuous_id.sub continuous_const

private theorem crossed : crossing gap 1 3 := by
  intro x _ i _
  exact ⟨1, (hasDerivAt_id' x).sub_const _, zero_lt_one⟩

example : ∃ v ∈ Ioc (1 : ℝ) 3, safe gap ∩ Icc 1 3 = Icc v 3 := by
  apply recovery_interval continuous_gap crossed (by norm_num)
  · intro h
    have : 0 ≤ gap true 1 := h true
    norm_num [gap] at this
  · intro i
    cases i <;> norm_num [gap]

-- Pointwise strict inequalities alone need not propagate for infinitely many rows.
example : ∃ f : ℕ → ℝ → ℝ, (∀ i, Continuous (f i)) ∧ (∀ i, 0 < f i 0) ∧
    ∀ x : ℝ, 0 < x → x ∉ safe f := by
  refine ⟨fun i x => 1 / ((i : ℝ) + 1) - x, fun _ => continuous_const.sub continuous_id,
    ?_, ?_⟩
  · intro i
    simp only [sub_zero]
    positivity
  · intro x hx h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    exact (not_le_of_gt hn) (sub_nonneg.mp (h n))
