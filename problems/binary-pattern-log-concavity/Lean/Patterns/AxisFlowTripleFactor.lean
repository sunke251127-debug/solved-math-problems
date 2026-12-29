import Patterns.AxisFlowTripleAbove

/-!
# Matching and ordinary increments with a common factorial

Multiply a coefficient of excess j by j factorial.
The matching selection and the remaining increments
then give two falling factorials and a binomial factor.
Only elementary monotonicity is needed to bound them.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R : ℝ}

theorem triple_factor (hi : i ≤ j) (a b : ℕ) :
    j.factorial*(a.choose i*b.choose (j-i)) =
      j.choose i*(a.descFactorial i*b.descFactorial (j-i)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.choose_mul_factorial_mul_factorial hi]
  ring

theorem triple_factor_low (hi : i ≤ j) (hu : u+i ≤ a+1) (hv : v+(j-i) ≤ b+1) :
    (j.choose i:ℝ)*((u:ℝ)^i*(v:ℝ)^(j-i)) ≤
      (j.factorial:ℝ)*((a.choose i:ℝ)*(b.choose (j-i):ℝ)) := by
  have hh : j.choose i*(u^i*v^(j-i)) ≤ j.factorial*(a.choose i*b.choose (j-i)) := by
    rw [triple_factor hi]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial a i))
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial b (j-i))))
  exact_mod_cast hh

theorem triple_factor_high (hi : i ≤ j) (hu : a ≤ u) (hv : b ≤ v) :
    (j.factorial:ℝ)*((a.choose i:ℝ)*(b.choose (j-i):ℝ)) ≤
      (j.choose i:ℝ)*((u:ℝ)^i*(v:ℝ)^(j-i)) := by
  have hh : j.factorial*(a.choose i*b.choose (j-i)) ≤ j.choose i*(u^i*v^(j-i)) := by
    rw [triple_factor hi]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hu _))
      ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hv _)))
  exact_mod_cast hh

end Patterns.Weighted.AxisFlow
