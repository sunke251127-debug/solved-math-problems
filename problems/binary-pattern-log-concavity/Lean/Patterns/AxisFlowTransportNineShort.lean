import Patterns.AxisFlowTransportNineOuter

/-!
# The width-nine short-word polynomial

Split at X - 5 and X. The upper part only needs Y at most
thirty-nine. The lower two parts work without this bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem nine_short (hx : 5 ≤ X) (hy : 0 ≤ Y) (hz : Y ≤ 39) :
    145*(X+1)*(X+3)*X*(X-1)*(Y+3) ≤
      ninePoly X Y*nineLine X Y*(nineLine X Y+1) := by
  rcases le_total Y (X-5) with h|h
  · obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u+Y :=
      ⟨X-5-Y,by linarith,by ring⟩
    rw [he]
    exact nine_small hu hy
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rcases le_total Y X with ha|ha
  · obtain ⟨v,hv,hw,hf⟩ : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 5 ∧ Y=u+v :=
      ⟨Y-u,by linarith,by linarith,by ring⟩
    rw [he,hf]
    exact nine_middle hu hv hw
  obtain ⟨v,hv,hw,hf⟩ : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 34 ∧ Y=u+5+v :=
    ⟨Y-u-5,by linarith,by linarith,by ring⟩
  rw [he,hf]
  exact nine_outer hu hv hw

end Patterns.Weighted.AxisFlow
