import Patterns.Cutoff
import Mathlib.Data.Nat.Fib.Basic

namespace Patterns

/-- Scaled gap of the literal word counts. The cutoff theorem uses it on positive support. -/
noncomputable def scaledGap (n k : ℕ) : ℝ :=
  (k + 1 : ℝ) * (1 - (wordCount n (k-1) : ℝ) * (wordCount n (k+1) : ℝ) /
    (wordCount n k : ℝ)^2)

/-- Limit of the scaled gap in a fixed positive odd column. -/
noncomputable def oddColumnConstant (k : ℕ) : ℝ :=
  1 - (k : ℝ) / (Nat.fib (k+3) : ℝ)^2

/-- Candidate sharp constant when only columns at or beyond the cutoff are retained. -/
noncomputable def cutoffConstant (r : ℕ) : ℝ := oddColumnConstant (firstOddAtLeast r)

theorem oddColumnConstant_lt_one (k : ℕ) (hk : 1 ≤ k) : oddColumnConstant k < 1 := by
  have hF : 0 < Nat.fib (k+3) := Nat.fib_pos.mpr (by omega)
  unfold oddColumnConstant
  have hpos : 0 < (k : ℝ) / (Nat.fib (k+3) : ℝ)^2 := by positivity
  linarith

/-- Advancing by two strictly decreases the Fibonacci deficit. -/
theorem oddColumnConstant_step (k : ℕ) (hk : 1 ≤ k) :
    oddColumnConstant k < oddColumnConstant (k+2) := by
  let a : ℝ := Nat.fib (k+3)
  let b : ℝ := Nat.fib (k+2+3)
  have ha' : 0 < Nat.fib (k+3) := Nat.fib_pos.mpr (by omega)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast ha'
  have hab' : 2 * Nat.fib (k+3) ≤ Nat.fib (k+2+3) := by
    rw [show k+2+3 = (k+3)+2 by omega, @Nat.fib_add_two (k+3)]
    have := Nat.fib_le_fib_succ (n := k+3)
    omega
  have hab : 2*a ≤ b := by dsimp [a, b]; exact_mod_cast hab'
  have hb : 0 < b := by linarith
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ 2*a) hab
  change 1 - (k : ℝ)/a^2 < 1 - ((k+2 : ℕ) : ℝ)/b^2
  apply sub_lt_sub_left
  apply (div_lt_div_iff₀ (sq_pos_of_pos hb) (sq_pos_of_pos ha)).2
  push_cast
  have hk' : (k : ℝ) + 2 < 4*k := by exact_mod_cast (show k+2 < 4*k by omega)
  calc
    _ < (4*(k : ℝ))*a^2 := mul_lt_mul_of_pos_right hk' (sq_pos_of_pos ha)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) k)]

/-- On positive even columns the scaled gap exceeds one. -/
theorem scaledGap_even_gt_one (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : k ≤ (2*n-2)/3) (he : k%2 = 0) : 1 < scaledGap n k := by
  have hu : 0 < wordCount n k := by
    rw [wordCount_eq_M n k hn]
    exact (diagonal_pos_iff n k).2 (by omega)
  have hU : 0 < (wordCount n k : ℝ) := by exact_mod_cast hu
  have hbound : ((k : ℝ)+1) *
      ((wordCount n (k-1) : ℝ)*(wordCount n (k+1) : ℝ)) <
      (k : ℝ)*(wordCount n k : ℝ)^2 := by
    exact_mod_cast wordCount_even_gap n k hn hk hi he
  unfold scaledGap
  field_simp [ne_of_gt hU]
  nlinarith only [hbound]

end Patterns
