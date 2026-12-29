import Patterns.AxisFlowPivotSixFloor

/-!
# Two polynomial regions for the length comparison

Split along nine times the length equal to four times
the surplus slot count. On either side, substituting
the nonnegative difference clears all negative coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

set_option maxHeartbeats 2400000 in
theorem short (hu : 0 ≤ x) (hy : 0 ≤ Y) :
    let X := 5+9/4*Y+x
    240*(X-1)*(X+1)^2*(2*Y+7)^2*(Y+3)*(Y+4) ≤
      (Y+5)*(Y+6)*(19*X+14*Y+5)*poly X Y := by
  dsimp only
  rw [← sub_nonneg]
  unfold poly innerPoly lowerPoly tailPoly firstWeight secondWeight thirdWeight fourthWeight
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
theorem long (hu : 0 ≤ x) (hv : 0 ≤ y) :
    let X := 5+x
    let Y := 4/9*x+y
    240*(X-1)*(X+1)^2*(2*Y+7)^2*(Y+3)*(Y+4) ≤
      (Y+5)*(Y+6)*(19*X+14*Y+5)*poly X Y := by
  dsimp only
  rw [← sub_nonneg]
  unfold poly innerPoly lowerPoly tailPoly firstWeight secondWeight thirdWeight fourthWeight
  ring_nf
  positivity

theorem scalar (hx : 5 ≤ X) (hy : 0 ≤ Y) :
    240*(X-1)*(X+1)^2*(2*Y+7)^2*(Y+3)*(Y+4) ≤
      (Y+5)*(Y+6)*(19*X+14*Y+5)*poly X Y := by
  rcases le_total (9*Y) (4*(X-5)) with hh|hh
  · obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+9/4*Y+u :=
      ⟨X-5-9/4*Y,by linarith,by ring⟩
    rw [he]
    exact short hu hy
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  obtain ⟨v,hv,hf⟩ : ∃ v : ℝ, 0 ≤ v ∧ Y=4/9*u+v := ⟨Y-4/9*u,by linarith,by ring⟩
  rw [he,hf]
  exact long hu hv

end SixMoment

end Patterns.Weighted.AxisFlow
