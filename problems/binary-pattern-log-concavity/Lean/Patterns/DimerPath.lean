import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-! Activity polynomial of a finite path. Its derivative expresses
the previous activity polynomial without trigonometric weights. -/

noncomputable section
namespace Patterns.Weighted.PathSpectrum
open Polynomial
open scoped ComplexConjugate

def path : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | n+2 => path (n+1)+X*path n

theorem path_at_zero (n : ℕ) : eval 0 (path n)=1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [path]
    | 1 => simp [path]
    | n+2 => rw [path,eval_add,eval_mul,eval_X,zero_mul,add_zero,ih (n+1) (by omega)]

theorem path_degree (n : ℕ) : (path n).natDegree ≤ n/2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [path]
    | 1 => simp [path]
    | n+2 =>
      rw [path]
      apply natDegree_add_le_of_degree_le
      · exact (ih _ (by omega)).trans (by omega)
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X]
        have := ih n (by omega)
        omega

theorem derivative_path (n : ℕ) :
    (1+4*X)*derivative (path (n+1))=
      (2*((n:ℝ[X])+1))*path (n+1)-((n:ℝ[X])+2)*path n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [path]
    | 1 => norm_num [path]; ring
    | n+2 =>
      have h₁ := ih (n+1) (by omega)
      have h₂ := ih n (by omega)
      rw [show path (n+2+1)=path (n+2)+X*path (n+1) by rw [show n+2+1=n+1+2 by omega,path],
        derivative_add,derivative_mul,derivative_X]
      have h₃ : path (n+2)=path (n+1)+X*path n := by rw [path]
      push_cast at h₁ ⊢
      rw [show n+1+1=n+2 by omega] at h₁
      rw [h₃] at h₁ ⊢
      linear_combination h₁ + X*h₂

end Patterns.Weighted.PathSpectrum
