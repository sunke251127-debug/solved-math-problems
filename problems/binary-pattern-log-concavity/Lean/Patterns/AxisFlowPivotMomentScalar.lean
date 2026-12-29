import Patterns.AxisFlowPivotMomentFloor

/-!
# Nonnegative polynomials for all offsets

For X ≥ 6 remove three squares with nonnegative multipliers.
The only smaller X is five. It occurs at s = 4 and q = 1, so
the exact product of the two slot counts is eight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideMoment

set_option maxHeartbeats 1100000 in
theorem large (hx : 6 ≤ X) (hy : 0 ≤ Y) :
    12*(X+1)^2*(Y+2)*(Y+3) ≤ (Y+1)*poly X Y := by
  obtain ⟨u,hu,rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=6+u := ⟨X-6,by linarith,by ring⟩
  have he : 0 ≤ 11/20*u*Y*(22/3*u-Y)^2+
      157/100*u*Y*(Y-167/5)^2+(359/20*Y+127/1000*Y^2)*(Y-10)^2 := by positivity
  rw [← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,poly,innerPoly,tailPoly,firstWeight,nextWeight,lastWeight]
  ring_nf
  positivity

theorem small (hy : 0 ≤ Y) : 384*(Y+2)*(Y+3) ≤ (Y+1)*poly 5 Y := by
  have he : 0 ≤ (173/10*Y+8/25*Y^2)*(Y-31/5)^2 := by positivity
  rw [← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,poly,innerPoly,tailPoly,firstWeight,nextWeight,lastWeight]
  ring_nf
  positivity

end WideMoment

end Patterns.Weighted.AxisFlow
