import Patterns.TiltOutput

/-! Ordinary log-concavity of the references alone does not justify
testing full supports at a fixed index. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

def ones3 := band 0 2 1 1

theorem ones_base : Base 2 ones3 := by
  exact ⟨fun i hi => by simp [ones3,band,hi],
    fun i hi => by simp [ones3,band,hi.not_ge]⟩

theorem ones_row : Row 2 ones3 := row_band le_rfl zero_le_one zero_le_one

theorem ones_curve : curve ones3 0 = -1 := by norm_num [curve,ones3,band]

theorem ones_test : Test ones3 ones3 1 (4/9) := by
  intro t ht
  norm_num [poly,convolve,sum_range_succ,ones3,band]
  linarith only [mul_nonneg (sq_nonneg (t-1)) (by positivity : 0 ≤ 4*t^2+7*t+4)]

theorem ones_miss {r : ℝ} (hr : r < 1) : ¬ Universal 2 2 ones3 ones3 1 r := by
  intro h
  have hh := h (band 1 1 1 1) ones3 (row_band (by decide) zero_le_one zero_le_one) ones_row
  norm_num [mix,convolve,sum_range_succ,ones3,band] at hh
  exact hr.not_ge hh

end Patterns.Relative
