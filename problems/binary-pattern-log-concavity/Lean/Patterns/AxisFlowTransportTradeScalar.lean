import Patterns.AxisFlowTransportTradeHead

/-!
# Paying the forward cost with improved factors

This is the scalar comparison left after applying the ratio
estimates to the two sides of a pair.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem trade_scalar (hU : 0 < U)
    (he : ((k:ℝ)+1)*(q+1)*(rateHead p s q t*X*(X+1)) ≤
      (d:ℝ)^2*(A*prevRate p s q t)*U*(U+1)*(t+1)*(t+2)) :
    rateHead p s q t*X*(X+1) ≤
      ((d:ℝ)^2*fullCost p k s q t A+1)*U*(U+1)*(t+1)*(t+2) := by
  let R := U*(U+1)*(t+1)*(t+2)
  have hr : 0 ≤ R := by unfold R; positivity
  have hx : rateHead p s q t*X*(X+1) ≤ (d:ℝ)^2*fullCost p k s q t A*R := by
    rw [fullCost,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    unfold R
    linarith only [he]
  unfold R at hx hr
  linarith only [hx,hr]

end Patterns.Weighted.AxisFlow
