import Patterns.AxisFlowInverseSum

/-!
# Successive terms of the reversed column

The ratio of coefficients, after clearing the two
successive factorial factors, is the difference of two
squares. This form gives the exact scale for changing
the column and the activity at the same time.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {l i M m r j : ℕ} {x y u : ℝ}

theorem odd_coeff_nn (l i : ℕ) : 0 ≤ oddCoeff l i := Nat.cast_nonneg _

theorem odd_coeff_zero (l : ℕ) : oddCoeff l 0 = (l:ℝ)+1 := by
  simp [oddCoeff]

theorem odd_coeff_next (hi : i ≤ l) :
    oddCoeff l (i+1) * ((2*(i:ℝ)+3)*(2*i+2)) =
    oddCoeff l i * (((l:ℝ)+1)^2-((i:ℝ)+1)^2) := by
  have hf := congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq (l+i+1) (2*i+1+1))
  have hg := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq (l+i+1) (2*i+1))
  rw [show l+i+1-(2*i+1)=l-i by omega] at hg
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hi,Nat.cast_one,Nat.cast_ofNat] at hf hg
  rw [oddCoeff,oddCoeff,show l+(i+1)+1=l+i+1+1 by omega,show 2*(i+1)=2*i+1+1 by omega]
  linear_combination -(2*(i:ℝ)+2) * hf + ((l:ℝ)+i+2) * hg

theorem odd_term_next (x : ℝ) (hi : i ≤ l) :
    (oddCoeff l (i+1)*x^(i+1)) * ((2*(i:ℝ)+3)*(2*i+2)) =
    (oddCoeff l i*x^i) * ((((l:ℝ)+1)^2-((i:ℝ)+1)^2)*x) := by
  rw [pow_succ]
  linear_combination (x^i*x) * odd_coeff_next hi

end Patterns.Weighted.AxisFlow
