import Patterns.AxisFlowBiFirstSigns

/-!
# A polynomial certificate for the first marked kernel

Multiply the numerator by three to use integral coefficients.
There are three denominator groups and two signed corrections.
The identity can be checked in the polynomial ring before using
any coefficient inequalities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def firstNum : Series :=
  alphaNum*wordNum+delta 4*(xx*gatePoly xx+yy*gatePoly yy)

def firstMark : Series := firstNum*geometric^3

theorem first_shape : firstMark =
    alpha*wordFactor+delta 4*(xx*gatePoly xx+yy*gatePoly yy)*geometric^3 := by
  rw [firstMark,firstNum,alpha_form,wordFactor]
  ring

set_option maxHeartbeats 2500000 in
theorem first_poly : 3*firstNum =
    markOne*denom^2+(markTwo+minusPair*debtTwo)*denom+(markThree+minusPair*debtThree) := by
  simp only [firstNum,alphaNum,wordNum,markOne,markTwo,markThree,debtTwo,debtThree,
    plusPair,minusPair,five,delta,gatePoly,joint,together,denom]
  ring

theorem first_split : 3*firstMark =
    markOne*geometric+markTwo*geometric^2+markThree*geometric^3+
      minusPair*geometric^2*(debtTwo+debtThree*geometric) := by
  rw [firstMark,← mul_assoc,first_poly,pow_succ geometric 2,← mul_assoc,expand_two]
  ring

end Bi

end Patterns.Weighted.AxisFlow
