import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Hermite coefficients in the linear variable.
E m is the coefficient of t^m in exp(X t + t²). -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

def half (n : ℕ) : ℝ := if n % 2 = 0 then 1 / ((n/2).factorial : ℝ) else 0

def E (m : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (m+1), monomial i (half (m-i) / (i.factorial : ℝ))

theorem half_nonneg (n : ℕ) : 0 ≤ half n := by
  unfold half
  split
  · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  · exact le_rfl

theorem half_even (n : ℕ) : half (2*n) = 1/(n.factorial : ℝ) := by
  simp [half]

theorem half_odd (n : ℕ) : half (2*n+1) = 0 := by
  simp [half,Nat.add_mod]

theorem half_step (n : ℕ) : ((n:ℝ)+2) * half (n+2) = 2 * half n := by
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨k,rfl⟩ := h
    rw [show k+k=2*k by omega, show 2*k+2=2*(k+1) by omega,half_even,half_even,
      Nat.factorial_succ]
    have hp : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    push_cast
    field_simp
  · obtain ⟨k,rfl⟩ := h
    rw [show 2*k+1+2 = 2*(k+1)+1 by omega,half_odd,half_odd]
    ring

theorem coeff_E (m i : ℕ) :
    (E m).coeff i = if i ≤ m then half (m-i) / (i.factorial : ℝ) else 0 := by
  unfold E
  rw [finset_sum_coeff]
  simp only [coeff_monomial]
  simp [Finset.sum_ite_eq']

theorem coeff_nonneg (m i : ℕ) : 0 ≤ (E m).coeff i := by
  rw [coeff_E]
  split
  · exact div_nonneg (half_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem coeff_zero (n : ℕ) : (E n).coeff 0 = half n := by simp [coeff_E]

theorem deriv_E (n : ℕ) : derivative (E (n+1)) = E n := by
  ext i
  simp only [coeff_derivative,coeff_E,Nat.succ_sub_succ_eq_sub,Nat.succ_le_succ_iff]
  split
  · rw [Nat.factorial_succ]
    have hp : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
    push_cast
    field_simp
  · rw [zero_mul]

theorem deriv_zero : derivative (E 0) = 0 := by
  ext i
  simp [coeff_derivative, coeff_E]

end Patterns.Hermite
