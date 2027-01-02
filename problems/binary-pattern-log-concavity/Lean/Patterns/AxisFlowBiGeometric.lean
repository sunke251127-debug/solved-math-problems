import Patterns.AxisFlowBiJump

/-!
# The product of two geometric series

All coefficients are one. Clearing both denominators uses only
a finite difference in each variable, including at the axes.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def geometric : Series := diagonal reservoir

def denom : Series := (1-xx)*(1-yy)

theorem entry_geometric (i j : ℕ) : entry geometric i j=1 := by
  simp [geometric,entry_diagonal,reservoir]

theorem stable_geometric : Stable geometric := by
  apply Balanced.stable
  constructor <;> intros <;> simp [entry_geometric]

theorem denom_geometric : denom*geometric=1 := by
  apply entry_ext
  intro i j
  rw [denom,mul_assoc,sub_mul,one_mul,sub_mul,one_mul]
  simp only [entry_sub,entry_x_one,entry_y_one,entry_geometric,entry_one]
  cases i <;> cases j <;> simp

theorem clear_denom (k : ℕ) (h : F*denom^k=G*denom^k) : F=G := by
  have hh := congrArg (fun X : Series => X*geometric^k) h
  simpa only [mul_assoc,← mul_pow,denom_geometric,one_pow,mul_one] using hh

theorem geometric_denom : geometric*denom=1 := by
  rw [mul_comm,denom_geometric]

theorem geometric_cancel (n : ℕ) : geometric^n*denom^n=1 := by
  rw [← mul_pow,geometric_denom,one_pow]

end Bi

end Patterns.Weighted.AxisFlow
