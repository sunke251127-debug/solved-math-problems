import Patterns.AxisFlowCubicNormalize

/-!
# Second order products with a centered mark

The first factor starts at one and the marked factor
starts at zero. Separating the two first-order errors
avoids estimating the absolute third moment separately.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

structure CubicFactor (X : ℂ) (a w t : ℝ) : Prop where
  near : ‖X-1‖ ≤ 3*w*t
  first : ‖X-1-Complex.I*↑(a*t)‖ ≤ 6*(w*t)^2

structure CubicControl (X : ℂ) (v k w t : ℝ) : Prop where
  second : ‖X-Complex.I*t*(v:ℂ)‖ ≤ w/2*t^2*v
  third : ‖cubicError X v k t‖ ≤ w^2*t^3/6*v

theorem cubic_product_identity (X Y : ℂ) (a v b t : ℝ) :
    cubicError (X*Y) v (b+2*a*v) t =
      cubicError Y v b t+(X-1)*(Y-Complex.I*t*v)+
        (X-1-Complex.I*↑(a*t))*(Complex.I*t*v) := by
  unfold cubicError
  push_cast
  linear_combination ((a:ℂ)*t^2*v) * Complex.I_sq

theorem CubicFactor.product (hw : 0 ≤ w) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (ha : CubicFactor X a w t) (hb : CubicControl Y v b w t) :
    ‖cubicError (X*Y) v (b+2*a*v) t‖ ≤ 8*w^2*t^3*v := by
  rw [cubic_product_identity]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul (X-1),norm_mul (X-1-_),norm_mul (Complex.I*t),norm_mul Complex.I,
    Complex.norm_I,Complex.norm_of_nonneg hv,Complex.norm_of_nonneg ht]
  linarith only [hb.third,mul_le_mul ha.near hb.second (norm_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right ha.first (show 0 ≤ t*v by positivity),
    show 0 ≤ w^2*t^3*v by positivity]

end Patterns.Weighted.AxisFlow
