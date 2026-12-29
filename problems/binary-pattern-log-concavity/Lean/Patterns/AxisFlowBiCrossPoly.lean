import Patterns.AxisFlowBiCross

/-!
# An identity for the width-four cross term

Clearing two geometric denominators reduces the split to a polynomial
identity. This accounts for all degrees at once.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem expand_two (A B F : Series) :
    (A*denom^2+B*denom+F)*geometric^2=A+B*geometric+F*geometric^2 := by
  calc
    _ = A*(denom*geometric)^2+B*(denom*geometric)*geometric+F*geometric^2 := by ring
    _ = _ := by rw [denom_geometric,one_pow,mul_one,mul_one]

set_option maxHeartbeats 1200000 in
theorem cross_poly : crossNum =
    (jump+cubic+restZero)*denom^2+restOne*denom+restTwo := by
  rw [restOne,add_mul _ (3*joint^2*tailThree) denom,mul_assoc (3*joint^2) tailThree,tailThree_num]
  simp only [crossNum,gatePoly,jump,cubic,restZero,restTwo,layer_two,layer_three,
    layer_four,denom,together,joint]
  ring

theorem mixFactor_split : mixFactor = jump+cubic+rest := by
  rw [mixFactor,cross_poly,expand_two,rest]
  ring

end Bi

end Patterns.Weighted.AxisFlow
