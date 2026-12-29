import Patterns.AxisFlowTransportNineMiddle

/-!
# The outer strip for short words

Use the finite distance of at most thirty-four beyond X.
The square handles the remaining terms of degrees four and five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 1600000 in
theorem nine_outer {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : v ≤ 34) :
    145*((5+u)+1)*((5+u)+3)*(5+u)*((5+u)-1)*(u+5+v+3) ≤
      ninePoly (5+u) (u+5+v)*nineLine (5+u) (u+5+v)*(nineLine (5+u) (u+5+v)+1) := by
  have hd : 0 ≤ 34-v := sub_nonneg.mpr hw
  have he : 0 ≤ 11/50*v^3*(v-34)^2+(34-v)*(4*v^3+420*v^2)+
      u*(34-v)*(4*v^3+140*v^2) := by positivity
  rw [← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,nineLine,ninePoly,nineCore,nineTail,nineA,nineB,nineC]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
