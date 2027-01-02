import Patterns.AxisFlowBiPass

/-!
# Sign conditions for all cross powers

Once a seed passes the two-term test, addition and stable multiplication
can be used independently of the number of cross terms.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def StrongRun (F : Series) : Prop := ∀ m : ℕ, Good (F*mixFactor^m)

def Run (F : Series) : Prop := ∀ m : ℕ, Weak (F*mixFactor^m)

theorem StrongRun.weak (hf : StrongRun F) : Run F := fun m => (hf m).weak

theorem Run.start (hf : Run F) : Weak F := by
  simpa only [pow_zero,mul_one] using hf 0

theorem Run.add (hf : Run F) (hg : Run G) : Run (F+G) := by
  intro m
  rw [add_mul]
  exact (hf m).add (hg m)

theorem Run.mul (hf : Run F) (hs : Stable S) : Run (F*S) := by
  intro m
  rw [mul_right_comm]
  exact (hf m).mul hs

theorem Run.left (hs : Stable S) (hf : Run F) : Run (S*F) := by
  rw [mul_comm]
  exact hf.mul hs

theorem Run.cross (hf : Run F) : Run (F*mixFactor) := by
  intro m
  rw [mul_assoc,← pow_succ']
  exact hf (m+1)

theorem StrongRun.mul (hf : StrongRun F) (hs : Stable S) : StrongRun (F*S) := by
  intro m
  rw [mul_right_comm]
  exact (hf m).mul hs

theorem strong_even (d : ℕ) : StrongRun (delta (2*d)) :=
  closed_good.pure (good_even_jump d)

theorem run_even (d : ℕ) : Run (delta (2*d)) := (strong_even d).weak

end Bi

end Patterns.Weighted.AxisFlow
