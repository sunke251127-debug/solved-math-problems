import Patterns.AxisFlowTransportNineSmall

/-!
# The strip of width five above the diagonal

Subtract a sum of squares and a multiple of the distance to
the upper side of the strip. All remaining coefficients are positive.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 1600000 in
theorem nine_middle {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : v ≤ 5) :
    145*((5+u)+1)*((5+u)+3)*(5+u)*((5+u)-1)*(u+v+3) ≤
      ninePoly (5+u) (u+v)*nineLine (5+u) (u+v)*(nineLine (5+u) (u+v)+1) := by
  have hd : 0 ≤ 5-v := sub_nonneg.mpr hw
  have he : 0 ≤ 8000*(v-3)^2+4500*u*(v-3)^2+1000*u^2*(v-2)^2+
      50*u^3*(v-2)^2+(5-v)*(25+4*u)*v^3 := by positivity
  rw [← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,nineLine,ninePoly,nineCore,nineTail,nineA,nineB,nineC]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
