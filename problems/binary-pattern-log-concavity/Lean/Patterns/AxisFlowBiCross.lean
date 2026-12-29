import Patterns.AxisFlowBiTail

/-!
# Three stable parts of the width-four cross term

Write the cross term as the two lowest homogeneous layers plus a
stable remainder. Keep the powers of the geometric series factored
until the final polynomial identity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def gatePoly (X : Series) : Series := 1+X+X^2+X^3

def crossNum : Series := xx^2*gatePoly yy^2+yy^2*gatePoly xx^2

def mixFactor : Series := crossNum*geometric^2

def cubic : Series := 2*together*layer 2

def restZero : Series := 2*layer 2*joint

def restOne : Series := 2*layer 4+2*layer 2*joint+3*joint^2*tailThree

def restTwo : Series :=
  layer 3*joint^2+12*joint^2+layer 4+layer 2*joint+layer 4*joint^2

def rest : Series := restZero+restOne*geometric+restTwo*geometric^2

theorem stable_two : Stable 2 := by simpa using Stable.nat 2

theorem stable_three : Stable 3 := by simpa using Stable.nat 3

theorem stable_cubic : Stable cubic :=
  (stable_two.mul stable_together).mul (stable_layer 2)

theorem stable_restZero : Stable restZero :=
  (stable_two.mul (stable_layer 2)).mul stable_joint

theorem stable_restOne : Stable restOne :=
  ((stable_two.mul (stable_layer 4)).add stable_restZero).add
    ((stable_three.mul (stable_joint.pow 2)).mul stable_tailThree)

theorem stable_restTwo : Stable restTwo := by
  have h : Stable 12 := by simpa using Stable.nat 12
  have h₂ := stable_joint.pow 2
  exact (((((stable_layer 3).mul h₂).add (h.mul h₂)).add (stable_layer 4)).add
    ((stable_layer 2).mul stable_joint)).add ((stable_layer 4).mul h₂)

theorem stable_rest : Stable rest :=
  (stable_restZero.add (stable_restOne.mul stable_geometric)).add
    (stable_restTwo.mul (stable_geometric.pow 2))

end Bi

end Patterns.Weighted.AxisFlow
