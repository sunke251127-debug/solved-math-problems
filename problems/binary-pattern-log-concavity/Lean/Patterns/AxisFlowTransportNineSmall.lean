import Patterns.AxisFlowTransportNineLength

/-!
# A whole-product inequality below the diagonal

The diagonal has equation Y = X - 5. Translate the two
independent distances to the positive quadrant.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def nineLine (X Y : ℝ) := (31*X+15-3*Y)/32

set_option maxHeartbeats 1600000 in
theorem nine_small {u : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ Y) :
    145*((5+u+Y)+1)*((5+u+Y)+3)*(5+u+Y)*((5+u+Y)-1)*(Y+3) ≤
      ninePoly (5+u+Y) Y*nineLine (5+u+Y) Y*(nineLine (5+u+Y) Y+1) := by
  rw [← sub_nonneg,nineLine,ninePoly,nineCore,nineTail,nineA,nineB,nineC]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
