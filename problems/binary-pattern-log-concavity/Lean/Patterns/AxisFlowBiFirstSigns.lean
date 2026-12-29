import Patterns.AxisFlowBiFirstParts

/-!
# The signs of the three groups

Only the even differences, the degree-five exception, and the short
positive interior pair enter these three groups.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem run_markOne : Run markOne := by
  have h₁ : Stable 6 := by simpa using Stable.nat 6
  have h₂ : Stable 24 := by simpa using Stable.nat 24
  have h₃ : Stable 12 := by simpa using Stable.nat 12
  have a := strong_plus.weak.mul ((h₁.mul (stable_joint.pow 2)).add
    (h₂.mul (stable_joint.pow 3)))
  have b := ((run_even 1).mul stable_together).mul
    ((h₃.mul (stable_joint.pow 2)).add (stable_three.mul (stable_joint.pow 3)))
  exact ((a.add b).add ((run_even 2).mul (h₃.mul stable_joint))).add (run_five.mul stable_two)

theorem run_markTwo : Run markTwo := by
  have h : Stable 12 := by simpa using Stable.nat 12
  have a := (run_even 1).mul (stable_debtTwo.add (stable_together.mul (h.mul (stable_joint.pow 2))))
  exact (a.add (run_five.mul (stable_two.mul stable_joint))).add
    (strong_plus.weak.mul (stable_three.mul (stable_joint.pow 5)))

theorem run_markThree : Run markThree := by
  have h₁ : Stable 14 := by simpa using Stable.nat 14
  have h₂ : Stable 6 := by simpa using Stable.nat 6
  have a := (run_even 3).mul ((stable_two.mul stable_together).add h₁)
  exact (a.add ((run_even 4).mul h₂)).add
    (run_five.mul ((stable_two.mul (stable_joint.pow 2)).add Stable.one))

end Bi

end Patterns.Weighted.AxisFlow
