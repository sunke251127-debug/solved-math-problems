import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Patterns.DimerSignReverse

/-!
# A simple root test for the reversed polynomial

The coefficient of the linear term supplies a positive
derivative. No sign condition is imposed on the original
leading term, now the constant.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {n a : ℕ} {f : ℤ → ℝ} {x : ℝ}

def reverseSlope (n : ℕ) (f : ℤ → ℝ) (x : ℝ) :=
  ∑ i ∈ range (n+1), f i * (((n-i:ℕ):ℝ) * x^(n-i-1))

theorem reverse_deriv (n : ℕ) (f : ℤ → ℝ) (x : ℝ) :
    HasDerivAt (reverseAt n f) (reverseSlope n f x) x := by
  unfold reverseAt reverseSlope
  exact HasDerivAt.fun_sum (A:=fun i : ℕ => fun y : ℝ => f i * y^(n-i))
    (fun i _ => (hasDerivAt_pow (n-i) x).const_mul (f i))

theorem reverse_continuous (n : ℕ) (f : ℤ → ℝ) : Continuous (reverseAt n f) :=
  continuous_iff_continuousAt.mpr fun x => (reverse_deriv n f x).continuousAt

theorem reverse_slope_pos (hf : ∀ i : ℕ, i < n → 0 ≤ f i)
    (ha : a+1=n) (hp : 0 < f a) (hx : 0 ≤ x) : 0 < reverseSlope n f x := by
  unfold reverseSlope
  apply sum_pos'
  · intro i hi
    have := mem_range.mp hi
    rcases lt_or_ge i n with h|h
    · have := hf i h
      positivity
    simp [Nat.sub_eq_zero_of_le h]
  refine ⟨a,mem_range.mpr (by omega),?_⟩
  rw [show n-a=1 by omega,Nat.sub_self,Nat.cast_one,pow_zero,one_mul,mul_one]
  exact hp

end Patterns.Weighted.DimerSign
