import Patterns.Words
import Mathlib.Data.Real.Archimedean

namespace Patterns

/-- For columns two through four, multiplying the run formula by the column
factorial gives a sum of falling factorials involving at most six tiles. -/
private theorem thirdColumn_sum (t k : ℕ) (hk : k ≤ 4) :
    k.factorial * wordCount (t+10) k =
      ∑ m ∈ Finset.range 7, T (k+2) m * (t+10-m).descFactorial k := by
  have hz (i : ℕ) : T (k+2) (7+i) = 0 := by
    simp [T, show ¬ 7+i ≤ k+2 by omega]
  rw [wordCount_eq_M _ _ (by omega), M, show t+10+1 = 7+(t+4) by omega,
      Finset.sum_range_add]
  simp only [hz, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  ring

/-- The three polynomials are expressed at length t+10 so that every falling
factorial in the run formula has nonnegative factors. -/
private theorem thirdColumn_counts (t : ℕ) :
    2 * wordCount (t+10) 2 = 5*t^2+65*t+212 ∧
    6 * wordCount (t+10) 3 = 8*t^3+126*t^2+664*t+1170 ∧
    24 * wordCount (t+10) 4 = 13*t^4+210*t^3+1283*t^2+3510*t+3624 := by
  have extract (k : ℕ) (hk : k ≤ 4) := thirdColumn_sum t k hk
  constructor
  · change Nat.factorial 2 * wordCount (t+10) 2 = _
    rw [extract 2 (by decide)]
    simp +arith [Finset.sum_range_succ, T, Nat.descFactorial, Nat.choose]
    ring
  constructor
  · change Nat.factorial 3 * wordCount (t+10) 3 = _
    rw [extract 3 (by decide)]
    simp +arith [Finset.sum_range_succ, T, Nat.descFactorial, Nat.choose]
    ring
  · change Nat.factorial 4 * wordCount (t+10) 4 = _
    rw [extract 4 (by decide)]
    simp +arith [Finset.sum_range_succ, T, Nat.descFactorial, Nat.choose]
    ring

private theorem thirdColumn_real_counts (t : ℕ) :
    (wordCount (t+10) 2 : ℝ) = (5*(t:ℝ)^2+65*t+212)/2 ∧
    (wordCount (t+10) 3 : ℝ) = (8*(t:ℝ)^3+126*(t:ℝ)^2+664*t+1170)/6 ∧
    (wordCount (t+10) 4 : ℝ) = (13*(t:ℝ)^4+210*(t:ℝ)^3+1283*(t:ℝ)^2+3510*t+3624)/24 := by
  obtain ⟨h₂,h₃,h₄⟩ := thirdColumn_counts t
  constructor
  · apply (eq_div_iff (by norm_num)).mpr
    rw [mul_comm]
    exact_mod_cast h₂
  constructor
  · apply (eq_div_iff (by norm_num)).mpr
    rw [mul_comm]
    exact_mod_cast h₃
  · apply (eq_div_iff (by norm_num)).mpr
    rw [mul_comm]
    exact_mod_cast h₄

/-- The third column satisfies the sharp tail inequality at every supported length. -/
theorem wordCount_third_bound (n : ℕ) (hn : 1 ≤ n) (hi : 3 ≤ (2*n-2)/3) :
    256*(wordCount n 2*wordCount n 4) < 195*wordCount n 3^2 := by
  by_cases hsmall : n < 10
  · rw [wordCount_eq_M n 2 hn, wordCount_eq_M n 4 hn, wordCount_eq_M n 3 hn]
    have : n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
    rcases this with h|h|h|h <;> subst n <;> decide
  obtain ⟨t,rfl⟩ : ∃ t, n=t+10 := ⟨n-10, by omega⟩
  obtain ⟨h₂,h₃,h₄⟩ := thirdColumn_real_counts t
  have hpos : 0 < 195*(wordCount (t+10) 3 : ℝ)^2 -
      256*((wordCount (t+10) 2 : ℝ)*(wordCount (t+10) 4 : ℝ)) := by
    rw [h₂,h₃,h₄]
    ring_nf
    positivity
  exact_mod_cast (sub_pos.mp hpos)

/-- Any proposed lower bound above 61/64 fails already on the third column.
The polynomial comparison gives the explicit error bound 8/(t+1). -/
theorem wordCount_tail_larger_constant_fails (C : ℝ) (hC : (61:ℝ)/64 < C) :
    ∃ n : ℕ, 1 ≤ n ∧ 3 ≤ (2*n-2)/3 ∧
      4*((wordCount n 3 : ℝ)^2 - (wordCount n 2 : ℝ)*(wordCount n 4 : ℝ)) <
        C*(wordCount n 3 : ℝ)^2 := by
  have hδ : 0 < C-61/64 := sub_pos.mpr hC
  obtain ⟨t,ht⟩ := exists_nat_gt (8/(C-61/64))
  refine ⟨t+10, by omega, by omega, ?_⟩
  obtain ⟨h₂,h₃,h₄⟩ := thirdColumn_real_counts t
  have hb : 0 < (wordCount (t+10) 3 : ℝ) := by rw [h₃]; positivity
  have hrate : ((t:ℝ)+1)*(195*(wordCount (t+10) 3 : ℝ)^2 -
      256*(wordCount (t+10) 2 : ℝ)*(wordCount (t+10) 4 : ℝ)) <
      512*(wordCount (t+10) 3 : ℝ)^2 := by
    apply sub_pos.mp
    rw [h₂,h₃,h₄]
    ring_nf
    positivity
  have h₈ : 8 < ((t:ℝ)+1)*(C-61/64) := by
    linarith [(div_lt_iff₀ hδ).mp ht]
  have hscale := mul_lt_mul_of_pos_right h₈ (sq_pos_of_pos hb)
  apply (mul_lt_mul_iff_left₀ (show 0 < (t:ℝ)+1 by positivity)).mp
  nlinarith only [hrate,hscale]

end Patterns
