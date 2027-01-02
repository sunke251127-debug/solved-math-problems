import Patterns.ThreeBitMaximum

/-!
# Strict margins over both comparison rates

The slack d=1 suffices for a strict improvement over the tail
constant 2/3 and over the long-word reference at j≥3. The actual
maximum can be larger at j=3.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit

variable {j : ℕ}

theorem at_one (j : ℕ) :
    slope j 1 = 2*((j:ℝ)+4)/(3*((j:ℝ)+2)) := by
  unfold slope
  push_cast
  field_simp
  ring

theorem margin (hj : 3 ≤ j) (ho : j%2=1) :
    2/3 < top j ∧ 4/((j:ℝ)+2) < top j := by
  have he := ceiling hj ho 1
  rw [at_one] at he
  constructor
  · apply lt_of_lt_of_le _ he
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  apply lt_of_lt_of_le _ he
  have hi : 3 ≤ (j:ℝ) := by exact_mod_cast hj
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (show 0 < (j:ℝ)-2 by linarith) (show 0 < (j:ℝ)+2 by positivity)]

theorem exact_value (j : ℕ) :
    top j = if j=3 then 24/25 else 2*((j:ℝ)+4)/(3*((j:ℝ)+2)) := by
  by_cases h : j=3
  · subst j
    norm_num [top,best,slope]
  rw [if_neg h,← at_one]
  by_cases h' : j=5
  · subst j
    norm_num [top,best,slope]
  rw [top,best,if_neg h,if_neg h']

end Patterns.Weighted.ThreeBit
