import Patterns.AxisFlowBiShift

/-!
# The exceptional gap after a quadratic shift

At distance two the second shift can land on the diagonal. Skew symmetry
forces that coefficient to vanish. Thus even after an arbitrary stable
multiplier only distance one needs a correction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem Good.jump_side (hf : Good F) (hij : i+2 ≤ j) :
    0 ≤ entry (jump*F) i j := by
  rw [jump,add_mul,entry_add,entry_x,entry_y,if_pos (by omega : 2 ≤ j)]
  apply add_nonneg
  · split
    · exact hf.pos _ _ (by omega)
    exact le_rfl
  by_cases he : i=j-2
  · rw [← he,hf.diag] <;> exact le_rfl
  exact hf.pos _ _ (by omega)

theorem Good.jump_weak (hf : Good F) : Weak (jump*F) := by
  intro S hs i j hij
  rw [mul_assoc]
  exact (hf.mul hs).jump_side hij

theorem weak_edge : Weak (jump*delta 1) := (good_delta 1).jump_weak

theorem Good.left (hs : Stable S) (hf : Good F) : Good (S*F) := by
  rw [mul_comm]
  exact hf.mul hs

theorem entry_nat (n : ℕ) (F : Series) (i j : ℕ) :
    entry ((n:Series)*F) i j = (n:ℝ)*entry F i j := by
  simpa only [map_natCast] using entry_scale (n:ℝ) F i j

theorem entry_x_one (F : Series) (i j : ℕ) :
    entry (xx*F) i j = if 1 ≤ i then entry F (i-1) j else 0 := by
  simpa only [pow_one] using entry_x F 1 i j

theorem entry_y_one (F : Series) (i j : ℕ) :
    entry (yy*F) i j = if 1 ≤ j then entry F i (j-1) else 0 := by
  simpa only [pow_one] using entry_y F 1 i j

end Bi

end Patterns.Weighted.AxisFlow
