import Patterns.AxisFlowTransportMomentLong

/-!
# A certificate through residual length thirteen

For the shorter lengths keep the full factor (t+1)(t+2).
The terms using 13−t account for the largest two mixed
coefficients in the slot sum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 800000 in
theorem moment_short (hx : 5 ≤ X) (hy : 0 ≤ Y) (ht : Y ≤ 13) :
    25*(X+1)*X*(X-1)*(Y+3) ≤ 3*(X+5)*momentPoly X Y := by
  obtain ⟨u,hu,rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  have hv := sub_nonneg.mpr ht
  have he : 0 ≤ (13-Y)*(21*u^3+146*u^2)+14*(u^2-4*Y)^2+
      3*(u*Y-u)^2+30*(Y-11)^2+57*u*(Y-9)^2 := by positivity
  rw [← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,momentPoly,momentCore,momentTail,momentA,momentB,momentC]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
