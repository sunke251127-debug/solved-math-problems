import Patterns.AxisFlowTransportNineFrom30

/-!
# The width nine length estimate from 40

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
theorem nine_from_40 (hx : 5 ≤ X) (hy : 40 ≤ Y) :
    882*(X+1)*(X+3)*(Y+2)*(Y+3) ≤ 4*(Y+1)*ninePoly X Y := by
  rcases le_total (X-5) (Y-40) with h|h
  · obtain ⟨u,v,hu,hv,hx',hy'⟩ :
        ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ X=5+u ∧ Y=40+u+v :=
      ⟨X-5,Y-40-(X-5),by linarith,by linarith,by ring,by ring⟩
    rw [hx',hy',← sub_nonneg,ninePoly,nineCore,nineTail,nineA,nineB,nineC]
    ring_nf
    positivity
  obtain ⟨u,v,hu,hv,hx',hy'⟩ :
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ X=5+u+v ∧ Y=40+v :=
    ⟨X-5-(Y-40),Y-40,by linarith,by linarith,by ring,by ring⟩
  have he : 0 ≤ 4*((4696*u+78000)*(u-33)^2+
      v*((111*u+8000)*(u-31)^2+100*v*(u-30)^2)) := by positivity
  rw [hx',hy',← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,ninePoly,nineCore,nineTail,nineA,nineB,nineC]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
