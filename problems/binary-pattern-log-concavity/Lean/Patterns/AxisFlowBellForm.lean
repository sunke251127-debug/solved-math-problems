import Patterns.AxisFlowBellCoordinate

/-!
# A bound for the signed quadratic combination

Scale the error by one plus the pressure
profile. The constant is uniform in the
standardized mean.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_form_norm (hy : ‖Y‖ ≤ 1) (hj : ‖bellDiff l Y‖ ≤ (1+g)*u)
    (hq : 0 ≤ q) (hl : q ≤ 1) :
    ‖bellForm q l Y‖ ≤ 2*(1+g^2)*(u^2+1) := by
  rw [bellForm]
  apply (norm_sub_le _ _).trans
  rw [norm_neg,norm_pow,norm_mul,Complex.norm_of_nonneg hq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hj 2,
    (mul_le_of_le_one_right hq hy).trans hl,sq_nonneg g,
    mul_nonneg (sq_nonneg (1-g)) (sq_nonneg u)]

theorem bell_form_err (hx : 0 ≤ x) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (hy : ‖Y-1‖ ≤ 2*x) (hj : ‖bellDiff l Y‖ ≤ (1+g)*u)
    (hb : ‖bellDiff l Y-Complex.I*↑(g*u)‖ ≤ 2*(1+g)*x*u)
    (hq : 0 ≤ q) (hl : q ≤ 1) :
    ‖bellForm q l Y-↑(g^2*u^2-q)‖ ≤ (8*u^2+2)*(1+g^2)*x := by
  have he : ‖bellDiff l Y+Complex.I*↑(g*u)‖ ≤ 2*(1+g)*u := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_of_nonneg (mul_nonneg hg hu)]
    linarith only [hj,hu]
  have hm : bellForm q l Y-↑(g^2*u^2-q) =
      -((bellDiff l Y-Complex.I*↑(g*u))*(bellDiff l Y+Complex.I*↑(g*u)))-
        (q:ℂ)*(Y-1) := by
    rw [bellForm,mul_comm (bellDiff l Y-Complex.I*↑(g*u)),← sq_sub_sq,mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [hm]
  apply (norm_sub_le _ _).trans
  rw [norm_neg,norm_mul,norm_mul (q:ℂ),Complex.norm_of_nonneg hq]
  linarith only [mul_le_mul hb he (norm_nonneg _) (by positivity),
    (mul_le_of_le_one_left (norm_nonneg (Y-1)) hl).trans hy,
    mul_nonneg (sq_nonneg (1-g)) (show 0 ≤ x*u^2 by positivity),
    mul_nonneg (sq_nonneg g) hx]

end Patterns.Weighted.AxisFlow
