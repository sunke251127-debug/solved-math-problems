import Patterns.AxisFlowTransportSixthRate

/-!
# Small residual lengths at intermediate widths

At the first four lengths the product of the last three rising
factors is at most fifty-seven times the first factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem sixth_short_factors (hx : 1 ≤ X) (hu : X ≤ 4) :
    X*(X+1)*(X+2)*(X+3) ≤ 57*X^2 := by
  have hp := zero_lt_one.trans_le hx
  have ht : (X+1)*(X+2)*(X+3) ≤ 57*X := by
    have h2 := mul_le_mul_of_nonneg_right hu hp.le
    have h3 := mul_le_mul_of_nonneg_right hu (sq_nonneg X)
    linarith only [hx,h2,h3]
  linarith only [mul_le_mul_of_nonneg_left ht hp.le]

theorem sixth_short (hx : 1 ≤ X) (hu : X ≤ 4) (hy : 456 ≤ Y)
    (hh : 0 ≤ A) (he : 9/2000*Y^4 ≤ X*(X+1)*(X+2)*(X+3)*A) :
    16*Y^2 ≤ X^2*(A+40000) := by
  have ht : 912 ≤ 9/2000*Y^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg Y),he,
    mul_le_mul_of_nonneg_right (sixth_short_factors hx hu) hh,sq_nonneg X]

end Patterns.Weighted.AxisFlow
