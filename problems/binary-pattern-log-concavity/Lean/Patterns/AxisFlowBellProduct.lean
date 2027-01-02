import Patterns.AxisFlowBellFree
import Patterns.AxisFlowBellTile

/-!
# Adding centered displacements

In a product of two characteristic functions
the mixed quadratic error only needs one
displacement estimate. Retain the modulus bound
on the same factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_product (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (ha : ‖X-1+↑(x/2:ℝ)‖ ≤ v*x) (hb : ‖Y-1+↑(y/2:ℝ)‖ ≤ v*y)
    (hn : ‖Y‖ ≤ 1) (hl : ‖Y-1‖ ≤ v/2) :
    ‖X*Y-1+↑((x+y)/2:ℝ)‖ ≤ 5/4*v*(x+y) := by
  have he : X*Y-1+↑((x+y)/2:ℝ) =
      (X-1+↑(x/2:ℝ))*Y+(Y-1+↑(y/2:ℝ))-(↑(x/2:ℝ):ℂ)*(Y-1) := by
    push_cast
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ x/2)]
  linarith only [ha,hb,mul_le_of_le_one_right (norm_nonneg (X-1+↑(x/2:ℝ))) hn,
    mul_le_mul_of_nonneg_left hl hx,mul_nonneg hv hy]

theorem bell_turn (hx : 0 ≤ x) (hu : |u| ≤ v) (ha : ‖X-1+↑(x/2:ℝ)‖ ≤ 5/4*v*x) :
    ‖bellRem (X*phaseUnit u) u (x+u^2)‖ ≤ 2*v*(x+u^2) := by
  have hv := (abs_nonneg u).trans hu
  have he : bellRem (X*phaseUnit u) u (x+u^2) =
      (X-1+↑(x/2:ℝ))*phaseUnit u+bellRem (phaseUnit u) u (u^2)-
        (↑(x/2:ℝ):ℂ)*(phaseUnit u-1) := by
    unfold bellRem
    push_cast
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,phase_norm_one,mul_one,norm_mul,
    Complex.norm_of_nonneg (by positivity : 0 ≤ x/2)]
  linarith only [ha,bell_scaled hu,mul_le_mul_of_nonneg_left ((phase_unit_le u).trans hu) hx,
    mul_nonneg hv (sq_nonneg u),mul_nonneg hv hx]

end Patterns.Weighted.AxisFlow
