import Patterns

open Filter Topology

namespace Patterns.TwoRun

-- Literal counting, including an overlap and an initial zero-run.
example : occurrences [false, false] [false, false, false] = 2 := by decide
example : score 2 2 [true, false, false, true, true, false, false, true, true] = 4 := by
  decide
example : count 1 3 6 2 = 11 := by decide
example : count 2 2 6 2 = 11 := by decide
example : count 3 1 6 2 = 11 := by decide
example : count 2 3 6 2 = 7 := by decide
example : count 1 1 6 2 = 10 := by decide
example : count 2 3 6 2 = coeff 3 6 2 := count_eq_coeff 1 2 6 2
example : coeff 3 6 2 = 7 := by decide
example : count 3 3 5 1 = 10 := by
  rw [count_short (by decide) (by decide) (by decide)]
  decide

example : cutoff 0 5 = 1 := by norm_num [cutoff]
example : cutoff 1 2 = 61/64 := by norm_num [cutoff, C, firstOddAtLeast]
example : cutoff 2 1 = 47/49 := by norm_num [cutoff, C, firstOddAtLeast]
example : cutoff 2 2 = 1675/1681 := by norm_num [cutoff, C, firstOddAtLeast]
example : cutoff 3 3 = 20155/20164 := by norm_num [cutoff, C, firstOddAtLeast]
example : column 1 2 = 27/25 := by norm_num [column, C]
example : column 2 2 = 293/289 := by norm_num [column, C]

-- The 001 cutoff and the two boundary regimes for longer factors.
example (r : ℕ) (hr : 1 ≤ r) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ r ≤ k ∧ 0 < count 2 1 n k ∧
      x = scaled 2 1 n k} = cutoffConstant r := by
  rw [← cutoff_one]
  exact small_cutoff_sInf 1 0 r (by decide) hr
example : column 2 2 < scaled 2 2 6 2 :=
  last_column_bound 1 1 6 2 (by decide) (by decide)
example : column 5 1 < scaled 3 4 6 1 :=
  short_column_bound 2 3 6 1 (by decide) (by decide) (by decide)

-- An interior case, certified with natural numbers using the reduction.
example : column 2 1 < scaled 2 2 6 1 := by
  rw [scaled_eq_gap]
  exact (gap_gt_iff 2 6 1 (by decide) (by decide)).mpr (by decide)

example : Tendsto (fun n => scaled 2 2 n 3) atTop (𝓝 (1675/1681 : ℝ)) := by
  have h : cutoff 2 2 = 1675/1681 := by norm_num [cutoff, C, firstOddAtLeast]
  rw [← h]
  exact scaled_cutoff_tendsto 1 1 2 (by decide)

example (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ 0 < count 2 2 n 1 ∧
    scaled 2 2 n 1 < 24/25 := by
  exact larger_fails 1 1 1 (by decide) (24/25) (by norm_num [cutoff, C, firstOddAtLeast]) N

end Patterns.TwoRun
