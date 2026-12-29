import Patterns.AxisFlowCentralMove

/-!
# Polynomial bounds for the two amplitude errors

The product estimate uses the actual first factor
and the model second factor. This keeps the degree
independent of the mode.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def levelCost (u : ℝ) := 4*u^4+24*u^2+40
def stepCost (u : ℝ) := 2*u^2+32
def centralCost (u : ℝ) := (1+u^2)*(8*u^4+70*u^2+240)

theorem central_product (hx : ‖X‖ ≤ a) (hy : ‖Y-V‖ ≤ b)
    (hu : ‖X-U‖ ≤ e) (hv : ‖V‖ ≤ d) :
    ‖X*Y-U*V‖ ≤ a*b+e*d := by
  rw [show X*Y-U*V=X*(Y-V)+(X-U)*V by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem central_level_cost (hu : 0 ≤ u) :
    9*u^2+8 ≤ levelCost u ∧
    u+(9*u^2+8)*u ≤ levelCost u ∧
    22*u^2+(9*u^2+8)*(u^2/8)+32 ≤ levelCost u := by
  unfold levelCost
  have h₂ := sq_nonneg u
  have h₄ : 0 ≤ u^4 := by positivity
  refine ⟨by linarith only [h₂,h₄],?_,by linarith only [h₂,h₄]⟩
  linarith only [sq_nonneg (2*u^2-9/4*u),sq_nonneg (u-1),h₂]

theorem central_step_cost (hu : 0 ≤ u) :
    30*u+(9*u^2+8)*(3/25*u) ≤ stepCost u*u := by
  unfold stepCost
  linarith only [hu,show 0 ≤ u^3 by positivity]

end Patterns.Weighted.AxisFlow
