import Patterns.FiniteAxisPoly

/-!
# The unscaled Fibonacci denominator

Computing in the original weight z gives integer coefficients for
both branches, including when P is bigger than one.
-/

namespace Patterns.Weighted.FiniteAxis.IntPoly
open Switch

def fib (P : ℕ) : ℕ → Coeff
  | 0 => [1]
  | 1 => [P]
  | j+2 => add (times P (fib P (j+1))) (0 :: fib P j)

variable {P : ℕ} {z : ℝ}

theorem value_fib (hp : 1 ≤ P) (z : ℝ) (j : ℕ) :
    value z (fib P j) = (P:ℝ)^j * pol (z/(P:ℝ)^2) j := by
  have ht : (0:ℝ) < P := by positivity
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simp [fib,value,pol]
    | j+2 =>
      rw [fib,value_add,value_times,value,Int.cast_zero,Int.cast_natCast,pol,
        ih (j+1) (by omega), ih j (by omega),pow_add (P:ℝ) j 2,pow_succ (P:ℝ) j]
      field_simp
      ring

theorem fib_pos (hp : 1 ≤ P) (hz : 0 ≤ z) (j : ℕ) : 0 < value z (fib P j) := by
  rw [value_fib hp]
  exact mul_pos (by positivity) (pol_pos (by positivity) j)

theorem loss_eq (hp : 1 ≤ P) (z : ℝ) (j : ℕ) :
    loss j (z/(P:ℝ)^2) = z^j / value z (fib P j)^2 := by
  rw [loss,value_fib hp,div_pow,mul_pow,← pow_mul,← pow_mul, mul_comm 2 j]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Patterns.Weighted.FiniteAxis.IntPoly
