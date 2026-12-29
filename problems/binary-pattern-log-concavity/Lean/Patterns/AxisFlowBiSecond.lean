import Patterns.AxisFlowBiSeven

/-!
# The second marked kernel at width four

The degree-seven exception and four even differences suffice for
the entire numerator. The two geometric factors occur twice each.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def wordNum : Series := xx^3*gatePoly yy+yy^3*gatePoly xx

def wordFactor : Series := wordNum*geometric^2

def secondMark : Series := delta 4*geometric^2*wordFactor

theorem second_num :
    delta 4*wordNum = seven+delta 6*joint+delta 2*joint^3+
      delta 4*together*joint^2+delta 4*2*joint^3 := by
  simp only [seven,delta,wordNum,gatePoly,joint,together]
  ring

theorem run_second_num : Run (delta 4*wordNum) := by
  rw [second_num]
  have h₂ : Run (delta 2) := run_even 1
  have h₄ : Run (delta 4) := run_even 2
  have h₆ : Run (delta 6) := run_even 3
  exact (((run_seven.add (h₆.mul stable_joint)).add (h₂.mul (stable_joint.pow 3))).add
    ((h₄.mul stable_together).mul (stable_joint.pow 2))).add
      ((h₄.mul stable_two).mul (stable_joint.pow 3))

theorem run_second : Run secondMark := by
  rw [secondMark,wordFactor,show delta 4*geometric^2*(wordNum*geometric^2)=
    delta 4*wordNum*geometric^4 by ring]
  exact run_second_num.mul (stable_geometric.pow 4)

end Bi

end Patterns.Weighted.AxisFlow
