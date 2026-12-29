import Patterns.AxisFlowTransportSixFloor

/-!
# The cubic estimate covers the cost of a four-step move

After splitting at X−5 = Y, both differences are polynomials
in independent nonnegative variables with positive coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 1400000 in
theorem six_square (hx : 5 ≤ X) (hy : 0 ≤ Y) :
    (X+1)*(X+3)*(2*Y+7)^2*(Y+3) ≤
      4*(4/5)*sixPoly X Y*(Y+5)*(Y+6) := by
  rcases le_total (X-5) Y with h|h
  · obtain ⟨u,v,hu,hv,hx',hy'⟩ :
        ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ X=5+u ∧ Y=u+v :=
      ⟨X-5,Y-(X-5),by linarith,by linarith,by ring,by ring⟩
    rw [hx',hy',← sub_nonneg,sixPoly,sixCore,sixTail,sixA,sixB,sixC]
    ring_nf
    positivity
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u+Y := ⟨X-5-Y,by linarith,by ring⟩
  rw [he,← sub_nonneg,sixPoly,sixCore,sixTail,sixA,sixB,sixC]
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
