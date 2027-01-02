import Patterns.AxisFlowBiMarkStep

/-!
# Multipliers built from stable factors and cross terms

A multiplier must keep the test valid with any number of additional
cross factors. This formulation treats both sign conditions at once.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

structure Preserver (S : Series) : Prop where
  run : ∀ {C : Series → Prop}, ClosedSide C → ∀ {F : Series},
    (∀ m : ℕ, C (F*mixFactor^m)) → ∀ m : ℕ, C (F*S*mixFactor^m)

theorem Stable.preserves (hs : Stable S) : Preserver S := by
  constructor
  intro C hc F h m
  rw [mul_right_comm]
  exact hc.mul (h _) hs

theorem preserves_cross : Preserver mixFactor := by
  constructor
  intro C _ F h m
  rw [mul_assoc,← pow_succ']
  exact h _

theorem Preserver.add (hs : Preserver S) (ht : Preserver T) : Preserver (S+T) := by
  constructor
  intro C hc F h m
  rw [mul_add,add_mul]
  exact hc.add (hs.run hc h m) (ht.run hc h m)

theorem Preserver.mul (hs : Preserver S) (ht : Preserver T) : Preserver (S*T) := by
  constructor
  intro C hc F h m
  rw [← mul_assoc F S T]
  exact ht.run hc (hs.run hc h) m

theorem Preserver.good (hs : Preserver S) (hf : StrongRun F) : Good (F*S) := by
  simpa only [pow_zero,mul_one] using hs.run closed_good hf 0

theorem Preserver.weak (hs : Preserver S) (hf : Run F) : Weak (F*S) := by
  simpa only [pow_zero,mul_one] using hs.run closed_weak hf 0

end Bi

end Patterns.Weighted.AxisFlow
