import Patterns.AxisPressureLoss
import Patterns.AxisPressureTrial

/-!
# A rational lower bound for powers close to one

The proof compares consecutive integer exponents by a
telescoping inequality. It avoids estimates involving logs
or square roots, even at the first exponent.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

variable {n : ℕ} {x y : ℝ}

theorem power_raise (hx : 0 ≤ x) (hxy : x ≤ y) (he : (n:ℝ)*(y-x)=1-y) :
    x^n ≤ y^(n+1) := by
  have hm : ((n:ℝ)+1)*y - n*x = 1 := by linarith only [he]
  simpa only [hm,mul_one] using power_tangent hx hxy n

theorem six_power (hn : 124 ≤ n) : 1/480 < (1-6/(n:ℝ))^n := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [show (124:ℕ)=31*4 by decide,pow_mul]
    norm_num
  | succ n hn ih =>
    have hh : (124:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    apply ih.trans_le
    rw [Nat.cast_succ]
    apply power_raise
    · rw [sub_nonneg,div_le_iff₀ hp]
      linarith
    · exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) hp (by linarith)) 1
    field_simp
    ring

end Patterns.Weighted.AxisPressure
