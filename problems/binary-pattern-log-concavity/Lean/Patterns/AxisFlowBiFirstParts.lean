import Patterns.AxisFlowBiBeta

/-!
# Grouping the first marked numerator by denominators

Separate the terms carrying the signed factor. Each of those gets
at least two geometric denominators. This lets the unrestricted
length comparison handle the whole signed contribution.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def markOne : Series :=
  plusPair*(6*joint^2+24*joint^3)+delta 2*together*(12*joint^2+3*joint^3)+
    delta 4*(12*joint)+five*2

def markTwo : Series :=
  delta 2*(18*joint^4+together*(12*joint^2))+five*(2*joint)+plusPair*(3*joint^5)

def markThree : Series := delta 6*(2*together+14)+delta 8*6+five*(2*joint^2+1)

def debtTwo : Series := 18*joint^4

def debtThree : Series := 48*joint^3+30*joint^4+9*joint^5+3*joint^6

theorem stable_debtTwo : Stable debtTwo := by
  have h : Stable 18 := by simpa using Stable.nat 18
  exact h.mul (stable_joint.pow 4)

theorem stable_debtThree : Stable debtThree := by
  have h₁ : Stable 48 := by simpa using Stable.nat 48
  have h₂ : Stable 30 := by simpa using Stable.nat 30
  have h₃ : Stable 9 := by simpa using Stable.nat 9
  exact (((h₁.mul (stable_joint.pow 3)).add (h₂.mul (stable_joint.pow 4))).add
    (h₃.mul (stable_joint.pow 5))).add (stable_three.mul (stable_joint.pow 6))

end Bi

end Patterns.Weighted.AxisFlow
