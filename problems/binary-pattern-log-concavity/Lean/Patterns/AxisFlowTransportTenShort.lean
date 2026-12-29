import Patterns.AxisFlowTransportTenSquares

/-!
# The shorter products at width ten

The whole product comparison is used up to length fifteen
provided the length is at most eight times the hit difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 800000 in
theorem ten_short_square (hx : 5 ≤ X) (hy : 0 ≤ Y) (ht : Y ≤ 15) :
    400*(X+1)*X*(X-1)*(Y+3) ≤ (X+5)*tenPoly X Y := by
  obtain ⟨u,hu,rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  have hv := sub_nonneg.mpr ht
  have he : 0 ≤ (15-Y)*(260*u^3+1900*u^2)+100*(u^2-u*Y/4-6*Y)^2+
      128*(u^2-3*Y)^2+1000*u*(Y-6)^2 := by positivity
  rw [← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,tenPoly,tenCore,tenTail,momentA,momentB,momentC]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
