import Patterns.Words
import Mathlib.Data.Real.Archimedean

namespace Patterns

/-- The first three coefficients only need tilings with at most four tiles. -/
private theorem truncate_four (t r k : ℕ) (hr : r ≤ 4) :
    M (t+5) r k = ∑ m ∈ Finset.range 5, T r m * (t+5-m).choose k := by
  have hz (i : ℕ) : T r (5+i) = 0 := by
    simp [T, show ¬ 5+i ≤ r by omega]
  rw [M, show t+5+1 = 5+(t+1) by omega, Finset.sum_range_add]
  simp [hz]

private theorem twice_choose_two (j : ℕ) : (j+1).choose 2 * 2 = (j+1)*j := by
  simpa using Nat.choose_succ_right_eq (j+1) 1

/-- Writing n=t+5 removes subtraction from all three counting formulas. -/
private theorem first_three_counts (t : ℕ) :
    wordCount (t+5) 0 = 2 ∧ wordCount (t+5) 1 = 3*t+8 ∧
    2*wordCount (t+5) 2 = 5*t^2+15*t+12 := by
  have extract (k : ℕ) (hk : k ≤ 2) := (wordCount_eq_M (t+5) k (by omega)).trans
    (truncate_four t (k+2) k (by omega))
  constructor
  · rw [extract 0 (by decide)]
    simp [Finset.sum_range_succ, T]
  constructor
  · rw [extract 1 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_one_right]
    change 0+0*(t+5-0)+0*(t+5-1)+2*(t+5-2)+1*(t+5-3)+0*(t+5-4) = 3*t+8
    omega
  · rw [extract 2 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    change 2*(0+0*(t+5-0).choose 2+0*(t+5-1).choose 2+1*(t+5-2).choose 2+
      3*(t+5-3).choose 2+1*(t+5-4).choose 2) = 5*t^2+15*t+12
    rw [show t+5-2=t+2+1 by omega, show t+5-3=t+1+1 by omega, show t+5-4=t+1 by omega]
    nlinarith only [twice_choose_two (t+2), twice_choose_two (t+1), twice_choose_two t]

/-- Every real constant above 8/9 fails on some row, already at k=1. -/
theorem wordCount_larger_constant_fails (c : ℝ) (hc : (8:ℝ)/9 < c) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 ≤ (2*n-2)/3 ∧
      2*((wordCount n 1 : ℝ)^2 - (wordCount n 0 : ℝ)*(wordCount n 2 : ℝ)) <
        c*(wordCount n 1 : ℝ)^2 := by
  have hδ : 0 < 9*c-8 := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt (70/(9*c-8))
  refine ⟨t+5, by omega, by omega, ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := first_three_counts t
  have h₂' : 2*(wordCount (t+5) 2 : ℝ) = 5*(t:ℝ)^2+15*(t:ℝ)+12 := by exact_mod_cast h₂
  have hx : (70:ℝ) < (9*c-8)*(3*(t:ℝ)+8) := calc
    70 < (t:ℝ)*(9*c-8) := (div_lt_iff₀ hδ).mp ht
    _ ≤ (9*c-8)*(3*(t:ℝ)+8) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) t]) hδ.le
  have hy := mul_lt_mul_of_pos_right hx (show 0 < 3*(t:ℝ)+8 by positivity)
  rw [h₀, h₁]
  push_cast
  nlinarith only [hy, h₂', Nat.cast_nonneg (α := ℝ) t]

/-- The factorially weighted first column has just one equality, at n = 25.
The comparison is made on the support of that column. -/
theorem wordCount_first_transition (n : ℕ) (hn : 3 ≤ n) :
    (2 * wordCount n 0 * wordCount n 2 < wordCount n 1 ^ 2 ↔ n < 25) ∧
    (2 * wordCount n 0 * wordCount n 2 = wordCount n 1 ^ 2 ↔ n = 25) ∧
    (wordCount n 1 ^ 2 < 2 * wordCount n 0 * wordCount n 2 ↔ 25 < n) := by
  by_cases h : 5 ≤ n
  · obtain ⟨t, rfl⟩ : ∃ t, n=t+5 := ⟨n-5, by omega⟩
    obtain ⟨h₀, h₁, h₂⟩ := first_three_counts t
    rw [h₀, h₁]
    have hid : (3*t+8)^2 + t*(t+2) =
        2*2*wordCount (t+5) 2 + 20*(t+2) := by
      nlinarith only [h₂]
    have hp : 0 < t+2 := by omega
    have hlt : t*(t+2) < 20*(t+2) ↔ t < 20 := Nat.mul_lt_mul_right hp
    have hgt : 20*(t+2) < t*(t+2) ↔ 20 < t := Nat.mul_lt_mul_right hp
    omega
  · have : n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl <;> decide

end Patterns
