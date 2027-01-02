import Patterns.AxisFlowCubicSquare

/-!
# Linear part of the reciprocal gap

First subtract the square of the increment. The exact
inverse relation then transfers the linear estimate to
the reciprocal with the opposite sign.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem cubic_unsquare (hn : ‖X-1‖ ≤ 3/2*w*t)
    (hl : ‖X^2-1-Complex.I*↑(2*a*t)‖ ≤ (w*t)^2) :
    ‖X-1-Complex.I*↑(a*t)‖ ≤ 2*(w*t)^2 := by
  have he : (2:ℂ)*(X-1-Complex.I*↑(a*t)) =
      (X^2-1-Complex.I*↑(2*a*t))-(X-1)^2 := by push_cast; ring
  have hh := norm_sub_le (X^2-1-Complex.I*↑(2*a*t)) ((X-1)^2)
  rw [← he,norm_mul,Complex.norm_two,norm_pow] at hh
  linarith only [hh,hl,pow_le_pow_left₀ (norm_nonneg _) hn 2,sq_nonneg (w*t)]

theorem cubic_reciprocal (ht : 0 ≤ t) (ha : 0 ≤ a) (hw : 2*a ≤ w)
    (hn : ‖X-1‖ ≤ 3/2*w*t) (hl : ‖X^2-1-Complex.I*↑(2*a*t)‖ ≤ (w*t)^2)
    (hi : Y*X=1) (hy : ‖Y‖ ≤ 2) : CubicFactor Y (-a) w t := by
  have hb : ‖Y-1‖ ≤ 3*w*t := by
    rw [show Y-1= -(Y*(X-1)) by rw [mul_sub,hi]; ring,norm_neg,norm_mul]
    exact (mul_le_mul hy hn (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  refine ⟨hb,?_⟩
  have he : Y-1-Complex.I*↑(-a*t) =
      -(Y*(X-1-Complex.I*↑(a*t)))-(Y-1)*(Complex.I*↑(a*t)) := by
    push_cast
    linear_combination hi
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_neg,norm_mul,norm_mul (Y-1),norm_mul Complex.I,Complex.norm_I,one_mul,
    Complex.norm_of_nonneg (mul_nonneg ha ht)]
  have hp : 0 ≤ w := by linarith only [ha,hw]
  linarith only [mul_le_mul hy (cubic_unsquare hn hl) (norm_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_right hb (mul_nonneg ha ht),
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ w*t^2),sq_nonneg (w*t)]

end Patterns.Weighted.AxisFlow
