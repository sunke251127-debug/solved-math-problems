import Patterns.AxisFlowBiCubicEntry

/-!
# The two parities of the cubic coefficient

The formulas use the zero extension of the previous binomial entry.
Thus the case of the first coefficient stays in the same comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem stride_prev (n a b : ℕ) :
    stride n (a+2) (a+2*b) = previous n b := by
  cases b with
  | zero =>
    rw [stride_skip n (a:=a+2) (i:=a+2*0) (by omega)]
    simp [previous]
  | succ b =>
    rw [previous_next]
    exact stride_hit n (by omega)

theorem cubic_even (n b : ℕ) :
    cubicVal n (2*b)=2*(bin n b+2*previous n b) := by
  have hp := stride_prev n 0 b
  rw [Nat.zero_add,Nat.zero_add] at hp
  rw [cubicVal,stride_hit n (show 2*b=0+2*b by omega),
    stride_skip n (a:=1) (i:=2*b) (by omega),hp,
    stride_skip n (a:=3) (i:=2*b) (by omega)]
  ring

theorem cubic_odd (n b : ℕ) :
    cubicVal n (2*b+1)=2*(2*bin n b+previous n b) := by
  have hp := stride_prev n 1 b
  rw [show 1+2*b=2*b+1 by omega] at hp
  rw [cubicVal,stride_skip n (a:=0) (i:=2*b+1) (by omega),
    stride_hit n (show 2*b+1=1+2*b by omega),
    stride_skip n (a:=2) (i:=2*b+1) (by omega),hp]
  ring

end Bi

end Patterns.Weighted.AxisFlow
