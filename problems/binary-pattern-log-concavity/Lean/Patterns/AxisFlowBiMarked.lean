import Patterns.AxisFlowBiFirst

/-!
# Recombining the two boundary contributions

The mixed coefficient from the marked row is grouped with its
neighbor before taking signs. In particular the first identity
uses both summands of the first marked kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def markStep : Series :=
  along unitPart*up (step 4)+up unitPart*along (step 4)

def markDomino : Series :=
  along unitPart*along (step 4)*up (domino 4)+up unitPart*up (step 4)*along (domino 4)

theorem mark_step_form : markStep=joint*(xx*gatePoly xx+yy*gatePoly yy)*geometric := by
  rw [markStep,unit_x,unit_y,step_x,step_y,joint,geometric_lines]
  ring

theorem mark_domino_form : markDomino=joint^3*wordFactor := by
  rw [markDomino,unit_x,unit_y,step_x,step_y,domino_x,domino_y,joint,wordFactor,
    wordNum,geometric_lines]
  ring

theorem marked_first : alpha*markDomino+beta*markStep=joint^3*firstMark := by
  rw [mark_domino_form,beta_form,mark_step_form,first_shape]
  ring

theorem marked_second : beta*markDomino=joint^5*secondMark := by
  rw [mark_domino_form,beta_form,secondMark]
  ring

theorem run_marked_first : Run (alpha*markDomino+beta*markStep) := by
  rw [marked_first]
  exact Run.left (stable_joint.pow 3) run_first

theorem run_marked_second : Run (beta*markDomino) := by
  rw [marked_second]
  exact Run.left (stable_joint.pow 5) run_second

end Bi

end Patterns.Weighted.AxisFlow
