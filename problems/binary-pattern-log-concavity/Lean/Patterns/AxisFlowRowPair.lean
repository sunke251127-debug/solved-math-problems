import Patterns.AxisFlowRowFree
import Patterns.AxisFlowPairKernels

/-!
# The two-tile row at width three

Starting at length seven this row is affine. Its prefix
sum is quadratic, including the term from a double tile.
The parameter may be any nonnegative real number.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem pair_start (z : ℝ) : pair 3 z 0=0 := by
  simp [pair,domino_at,convolve,(step_kernel _).zero]

theorem pair_seven (z : ℝ) : pair 3 z 7 = 18+3*z := by
  norm_num [pair,domino_at,convolve,sum_range_succ,step_value,(step_kernel _).zero]
  ring

theorem pair_tail (z : ℝ) (n : ℕ) :
    pair 3 z (7+n)=18+9*(n:ℝ)+(3+n)*z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa using pair_seven z
    | 1 =>
      norm_num [pair,domino_at,convolve,sum_range_succ,step_value,(step_kernel _).zero]
      ring
    | a+2 =>
      have ht := pair_affine (p:=3) (n:=7+a) (by omega) z
      rw [show 7+a+1=7+(a+1) by omega,ih (a+1) (by omega),ih a (by omega)] at ht
      rw [← Nat.add_assoc 7 a 2]
      push_cast at ht ⊢
      linarith only [ht]

theorem pair_sum_start (z : ℝ) : (unitPart ⊛ pair 3 z) 7=15+3*z := by
  rw [← prefix_formula]
  norm_num [pair,domino_at,convolve,sum_range_succ,step_value,(step_kernel _).zero]
  ring

theorem pair_sum (z : ℝ) (n : ℕ) :
    (unitPart ⊛ pair 3 z) (7+n)=15+9*(n:ℝ)*(n+3)/2+(n+2)*(n+3)/2*z := by
  induction n with
  | zero =>
    rw [Nat.add_zero,pair_sum_start,Nat.cast_zero]
    ring
  | succ n ih =>
    rw [← Nat.add_assoc,unit_step,ih,pair_tail,Nat.cast_succ]
    ring

end RowNewton

end Patterns.Weighted.AxisFlow
