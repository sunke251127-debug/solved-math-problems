import Patterns.AxisFlowBiPreserver

/-!
# The diagonal of one two-cell factor

Taking two copies of the same path factor yields two stable terms
and a multiple of the cross term. The activity may be arbitrarily large.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem diagonal_pair (z : ℝ) : diagonal (Dimer.pair 4 z) =
    diagonal (step 4)^2+scalar z^2*diagonal (domino 4)+
      scalar z*joint^4*mixFactor := by
  rw [mul_assoc (scalar z) (joint^4),← cross_shape]
  simp only [diagonal,Dimer.pair,along_add,up_add,along_conv,up_conv,along_scale,up_scale]
  ring

theorem preserves_pair (hz : 0 ≤ z) : Preserver (diagonal (Dimer.pair 4 z)) := by
  rw [diagonal_pair]
  have hs := Stable.const hz
  have h₁ := (stable_diagonal (step_kernel 4)).pow 2
  have h₂ := (hs.pow 2).mul domino_stable
  exact (h₁.add h₂).preserves.add
    ((hs.mul (stable_joint.pow 4)).preserves.mul preserves_cross)

theorem diagonal_empty : diagonal (parts unitPart 0) = 1 := diagonal_point

theorem along_empty : along (parts unitPart 0) = 1 := along_point

theorem up_empty : up (parts unitPart 0) = 1 := up_point

end Bi

end Patterns.Weighted.AxisFlow
