import Patterns.AxisFlowTransportNineFrom21

/-!
# The width nine length estimate from 30

Split according to which translated variable is larger.
On the length side all coefficients are nonnegative. The other
side needs only squares in the difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 1200000 in
theorem nine_from_30 (hx : 5 ≤ X) (hy : 30 ≤ Y) :
    822*(X+1)*(X+3)*(Y+2)*(Y+3) ≤ 4*(Y+1)*ninePoly X Y := by
  rcases le_total (X-5) (Y-30) with h|h
  · obtain ⟨u,v,hu,hv,hx',hy'⟩ :
        ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ X=5+u ∧ Y=30+u+v :=
      ⟨X-5,Y-30-(X-5),by linarith,by linarith,by ring,by ring⟩
    rw [hx',hy',← sub_nonneg,ninePoly,nineCore,nineTail,nineA,nineB,nineC]
    ring_nf
    positivity
  obtain ⟨u,v,hu,hv,hx',hy'⟩ :
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ X=5+u+v ∧ Y=30+v :=
    ⟨X-5-(Y-30),Y-30,by linarith,by linarith,by ring,by ring⟩
  have he : 0 ≤ 4*((3529*u+50000)*(u-23)^2+
      v*((110*u+6000)*(u-21)^2+100*v*(u-22)^2)) := by positivity
  rw [hx',hy',← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,ninePoly,nineCore,nineTail,nineA,nineB,nineC]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
