import Patterns.AxisFlowTransportMomentFloor

/-!
# A certificate from residual length fourteen

Translate the slot sum by five and the length by fourteen.
Two univariate corrections and one mixed square absorb all
negative coefficients of the translated polynomial.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 800000 in
theorem moment_long (hx : 5 ≤ X) (hy : 14 ≤ Y) :
    64*(X+1)*(X+3)*(Y+2)*(Y+3) ≤ 15*(Y+1)*momentPoly X Y := by
  obtain ⟨u,hu,rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ Y=14+v := ⟨Y-14,by linarith,by ring⟩
  have he : 0 ≤ 15*((70*u+600)*(u-3)^2+
      v*(3*u*(u-9)^2+25*(u-10)^2)+1/8*u*v*(4*u-3*v)^2) := by positivity
  rw [← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,momentPoly,momentCore,momentTail,momentA,momentB,momentC]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
