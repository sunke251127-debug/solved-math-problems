import Patterns.AxisFlowTransportTenShort

/-!
# Two product tests with the hit difference left explicit

Use the full available budget for both alternatives. This makes
the payment step identical even when the displacement depends on
the hit difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fullCost (p k s q t : ℕ) (A : ℝ) :=
  A*prevRate p s q t/(((k:ℝ)+1)*(q+1))

theorem pure_length_cost
    (he : 16*(((p:ℝ)-2)*d-1)^2*(((k:ℝ)+1)*(q+1)) ≤
      (d:ℝ)^2*(A*prevRate p s q t)*((t:ℝ)+1)^2) :
    DirectCost p s q t d (fullCost p k s q t A) := by
  left
  rw [fullCost,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [he]

theorem pure_head_cost
    (he : ((k:ℝ)+1)*(q+1)*(rateHead p s q t*((t:ℝ)+((p:ℝ)-2)*d)*((t:ℝ)+((p:ℝ)-2)*d+1)) ≤
      (d:ℝ)^2*(A*prevRate p s q t)*((s:ℝ)+1)*(s+2)*(t+1)*(t+2)) :
    DirectCost p s q t d (fullCost p k s q t A) := by
  right
  let R := ((s:ℝ)+1)*(s+2)*(t+1)*(t+2)
  have hr : 0 ≤ R := by unfold R; positivity
  have hx : rateHead p s q t*((t:ℝ)+((p:ℝ)-2)*d)*((t:ℝ)+((p:ℝ)-2)*d+1) ≤
      (d:ℝ)^2*fullCost p k s q t A*R := by
    rw [fullCost,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    unfold R
    linarith only [he]
  unfold R at hx hr
  linarith only [hx,hr]

end Patterns.Weighted.AxisFlow
