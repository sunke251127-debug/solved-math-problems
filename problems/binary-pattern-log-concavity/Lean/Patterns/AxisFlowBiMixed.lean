import Patterns.AxisFlowBiPath

/-!
# The cross term from a single marked slot

Expand one copy of the boundary row and keep its linear term in the
boundary weight. The initial value is zero because score zero does
not use a boundary slot.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def mixed (z : ℝ) : ℕ → Series
  | 0 => 0
  | i+1 =>
    along unitPart*along (unmarked 4 z i)*up (unmarked 4 z (i+1))+
      up unitPart*up (unmarked 4 z i)*along (unmarked 4 z (i+1))

def twice (z : ℝ) : Series := scalar z^2*diagonal (domino 4)

theorem stable_twice (hz : 0 ≤ z) : Stable (twice z) :=
  ((Stable.const hz).pow 2).mul domino_stable

theorem mixed_one (z : ℝ) : mixed z 1=markStep := by
  rw [mixed,unmarked_one,unmarked_zero,along_empty,up_empty,mul_one,mul_one,markStep]

theorem mixed_two (z : ℝ) :
    mixed z 2=markStep*plainRow z 1+scalar z*markDomino*plainRow z 0 := by
  rw [mixed,plain_zero,plainRow,unmarked_next,unmarked_one,unmarked_zero]
  simp only [markStep,markDomino,diagonal,along_add,up_add,along_scale,up_scale,
    along_conv,up_conv,along_empty,up_empty]
  ring

set_option maxHeartbeats 650000 in
theorem mixed_next (z : ℝ) (i : ℕ) :
    mixed z (i+2) = markStep*plainRow z (i+1)+scalar z*markDomino*plainRow z i+
      twice z*mixed z i := by
  cases i with
  | zero => rw [mixed_two,mixed,mul_zero,add_zero]
  | succ i =>
    rw [mixed,mixed,plainRow,plainRow,unmarked_next 4 z (i+1),unmarked_next 4 z i]
    simp only [markStep,markDomino,twice,diagonal,along_add,up_add,along_scale,up_scale,
      along_conv,up_conv]
    ring

end Bi

end Patterns.Weighted.AxisFlow
