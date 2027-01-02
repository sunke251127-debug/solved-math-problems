import Patterns.AxisFlowBiAlpha

/-!
# The determinant between the two tiles

Adding the domino row to the ordinary row leaves the determinant
unchanged. The two unrestricted rows then give a fourth difference
times a stable factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def beta : Series := minor (step 4) (domino 4)

theorem beta_free : beta=minor (unitPart ⊛ unitPart) (domino 4) := by
  rw [← step_double 4,beta,minor,minor,along_add,up_add]
  ring

theorem beta_form : beta=delta 4*joint^2*geometric^2 := by
  rw [beta_free,minor,free_x,free_y,domino_x,domino_y,delta,joint,geometric_lines]
  ring

theorem strong_beta : StrongRun beta := by
  rw [beta_form]
  exact ((strong_even 2).mul (stable_joint.pow 2)).mul (stable_geometric.pow 2)

theorem domino_stable : Stable (diagonal (domino 4)) := by
  rw [diagonal,domino_x,domino_y,show xx^6*lineX^2*(yy^6*lineY^2) =
      joint^6*geometric^2 by rw [joint,geometric_lines]; ring]
  exact (stable_joint.pow 6).mul (stable_geometric.pow 2)

theorem cross_shape :
    along (step 4)^2*up (domino 4)+along (domino 4)*up (step 4)^2 =
      joint^4*mixFactor := by
  rw [step_x,step_y,domino_x,domino_y,joint,mixFactor,crossNum,geometric_lines]
  ring

end Bi

end Patterns.Weighted.AxisFlow
