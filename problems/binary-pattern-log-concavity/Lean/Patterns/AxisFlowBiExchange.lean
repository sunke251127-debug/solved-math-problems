import Patterns.AxisFlowBiMixed

/-!
# A joint recurrence for two successive mixed terms

Combine the two boundary terms before the recursion. The two middle
multipliers are precisely those treated by the marked kernels.
Both starting values use the same first multiplier.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def exchange (z : ℝ) (i : ℕ) : Series :=
  alpha*mixed z (i+1)+scalar z*beta*mixed z i

theorem exchange_zero (z : ℝ) : exchange z 0=alpha*markStep := by
  rw [exchange,mixed_one,mixed,mul_zero,add_zero]

theorem exchange_one (z : ℝ) :
    exchange z 1 = alpha*markStep*plainRow z 1+
      scalar z*((alpha*markDomino+beta*markStep)*plainRow z 0) := by
  rw [exchange,mixed_two,mixed_one,plain_zero]
  ring

theorem exchange_next (z : ℝ) (i : ℕ) :
    exchange z (i+2) = alpha*markStep*plainRow z (i+2)+
      scalar z*((alpha*markDomino+beta*markStep)*plainRow z (i+1))+
      scalar z^2*(beta*markDomino*plainRow z i)+twice z*exchange z i := by
  rw [exchange,exchange,mixed_next z (i+1),mixed_next z i]
  ring

theorem weak_exchange (hz : 0 ≤ z) (i : ℕ) : Weak (exchange z i) := by
  have h₁ (j) := (preserves_plain hz j).weak run_marked_step
  have h₂ (j) := (preserves_plain hz j).weak run_marked_first
  have h₃ (j) := (preserves_plain hz j).weak run_marked_second
  have hs := Stable.const hz
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 =>
      rw [exchange_zero]
      exact run_marked_step.start
    | 1 =>
      rw [exchange_one]
      exact (h₁ _).add (Weak.left hs (h₂ _))
    | i+2 =>
      rw [exchange_next]
      exact (((h₁ _).add (Weak.left hs (h₂ _))).add
        (Weak.left (hs.pow 2) (h₃ _))).add
          (Weak.left (stable_twice hz) (ih i (by omega)))

end Bi

end Patterns.Weighted.AxisFlow
