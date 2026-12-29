import Patterns.AxisFlowBiStep

/-!
# One geometric series on each axis

Use one free coordinate in each direction. Both inverse identities
are coefficientwise and include the constant coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def lineX : Series := along reservoir

def lineY : Series := up reservoir

theorem entry_along (f : Coeffs) (i j : ℕ) : entry (along f) i j = f i*Conv.point j := by
  simpa only [up_point,mul_one] using entry_axes f Conv.point i j

theorem entry_up (f : Coeffs) (i j : ℕ) : entry (up f) i j = Conv.point i*f j := by
  simpa only [along_point,one_mul] using entry_axes Conv.point f i j

theorem unit_x : along unitPart=xx*lineX := by
  apply entry_ext
  intro i j
  rw [entry_along,entry_x_one,lineX]
  cases i <;> simp [unitPart,entry_along,reservoir]

theorem unit_y : up unitPart=yy*lineY := by
  apply entry_ext
  intro i j
  rw [entry_up,entry_y_one,lineY]
  cases j <;> simp [unitPart,entry_up,reservoir]

theorem line_x_inv : (1-xx)*lineX=1 := by
  rw [sub_mul,one_mul,← unit_x,lineX]
  apply entry_ext
  intro i j
  rw [entry_sub,entry_along,entry_along,entry_one]
  cases i <;> simp [unitPart,reservoir,Conv.point]

theorem line_y_inv : (1-yy)*lineY=1 := by
  rw [sub_mul,one_mul,← unit_y,lineY]
  apply entry_ext
  intro i j
  rw [entry_sub,entry_up,entry_up,entry_one]
  cases j <;> simp [unitPart,reservoir,Conv.point]

theorem geometric_lines : geometric=lineX*lineY := rfl

end Bi

end Patterns.Weighted.AxisFlow
