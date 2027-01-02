import Patterns.AxisFlowBiLines

/-!
# Rational forms of the two width-four tiles

The domino shifts the unrestricted pair by four. Subtracting
it from that pair leaves the ordinary step and cancels one of
the two geometric denominators.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem free_x : along (unitPart ⊛ unitPart)=xx^2*lineX^2 := by
  rw [along_conv,unit_x]
  ring

theorem free_y : up (unitPart ⊛ unitPart)=yy^2*lineY^2 := by
  rw [up_conv,unit_y]
  ring

theorem domino_x : along (domino 4)=xx^6*lineX^2 := by
  rw [show xx^6*lineX^2=xx^4*(xx^2*lineX^2) by ring,← free_x]
  apply entry_ext
  intro i j
  rw [entry_along,domino_at,entry_x]
  split
  · rw [entry_along,free_pair]
  rename_i hi
  rw [show i-4-1=0 by omega,Nat.cast_zero,zero_mul]

theorem domino_y : up (domino 4)=yy^6*lineY^2 := by
  rw [show yy^6*lineY^2=yy^4*(yy^2*lineY^2) by ring,← free_y]
  apply entry_ext
  intro i j
  rw [entry_up,domino_at,entry_y]
  split
  · rw [entry_up,free_pair]
  rename_i hj
  rw [show j-4-1=0 by omega,Nat.cast_zero,mul_zero]

theorem step_shape (X S : Series) (h : (1-X)*S=1) :
    X^2*S^2-X^6*S^2=X^2*gatePoly X*S := by
  calc
    _ = X^2*gatePoly X*S*((1-X)*S) := by rw [gatePoly]; ring
    _ = _ := by rw [h,mul_one]

theorem step_x : along (step 4)=xx^2*gatePoly xx*lineX := by
  have ht := congrArg along (step_double 4)
  rw [along_add,domino_x,free_x] at ht
  rw [← step_shape xx lineX line_x_inv,← ht,add_sub_cancel_right]

theorem step_y : up (step 4)=yy^2*gatePoly yy*lineY := by
  have ht := congrArg up (step_double 4)
  rw [up_add,domino_y,free_y] at ht
  rw [← step_shape yy lineY line_y_inv,← ht,add_sub_cancel_right]

end Bi

end Patterns.Weighted.AxisFlow
