import Patterns.AxisFlowUnaryRow

/-!
# A three-step factorial minor

The excess falls by three when the row index
increases by one. The two powers of the activity
on opposite sides have the same total degree.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_three (x : ℝ) (j : ℕ) :
    ((j:ℝ)+1)*(j+2)*(j+3)*poissonTerm x (j+3) = x^3*poissonTerm x j := by
  have hh := poisson_step x (j+2)
  rw [Nat.cast_add,Nat.cast_ofNat] at hh
  linear_combination ((j:ℝ)+1)*(j+2)*hh + x*poisson_two x j

theorem unary_pair_eq (x : ℝ) (j : ℕ) :
    ((j:ℝ)+4)*(j+5)*(j+6)*(poissonTerm x (j+6)*poissonTerm x j) =
      ((j:ℝ)+1)*(j+2)*(j+3)*poissonTerm x (j+3)^2 := by
  have hh := unary_three x (j+3)
  rw [Nat.cast_add,Nat.cast_ofNat] at hh
  linear_combination poissonTerm x j*hh - poissonTerm x (j+3)*unary_three x j

theorem unary_fraction (hx : 0 ≤ x) (hu : x ≤ 6000) :
    1000*((x+1)*(x+2)*(x+3)) ≤ 999*((x+4)*(x+5)*(x+6)) := by
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg x),sq_nonneg x,hx]

theorem unary_minor (z : ℝ) (k d : ℕ) (hj : j ≤ 6000) :
    1000*(unaryTarget z k d (j+6)*unaryTarget z k (d+4) j) ≤
      999*unaryTarget z k (d+2) (j+3)^2 := by
  have hh := unary_fraction (Nat.cast_nonneg (α:=ℝ) j) (by exact_mod_cast hj)
  have ht : 1000*(poissonTerm (unaryRate k) (j+6)*poissonTerm (unaryRate k) j) ≤
      999*poissonTerm (unaryRate k) (j+3)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < ((j:ℝ)+4)*(j+5)*(j+6) by positivity)
    linear_combination 1000*unary_pair_eq (unaryRate k) j +
      (poissonTerm (unaryRate k) (j+3))^2*hh
  unfold unaryTarget
  have hw := mul_le_mul_of_nonneg_left ht (sq_nonneg (z^(d+2)))
  rw [pow_add z d 4,pow_add z d 2]
  rw [pow_add z d 2] at hw
  linarith only [hw]

end Patterns.Weighted.AxisFlow
