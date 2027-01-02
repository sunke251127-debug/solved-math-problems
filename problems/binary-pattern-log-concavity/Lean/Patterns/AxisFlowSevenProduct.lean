import Patterns.AxisFlowSevenLevel

/-!
# Combining both levels and the window price

Use an upper bound on both levels to convert additive gains
into a relative gain in their product.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem product (hx : 6 ≤ X) (hy : X ≤ 2*Y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : A ≤ X) (hv : B ≤ X)
    (he : (10*Y-1)*C ≤ 10*Y*D) :
    (2*X+3)*(A*B*C) ≤ 2*X*((A+9/10)*(B+9/10)*D) := by
  have hl : (5*X-1)*C ≤ 5*X*D := by
    rcases le_total C D with h|h
    · linarith only [hc,mul_le_mul_of_nonneg_left h (show 0 ≤ X by linarith only [hx])]
    linarith only [he,mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h)]
  have hh : (5*X+9)*(A*B) ≤ 5*X*((A+9/10)*(B+9/10)) := by
    linarith only [hx,mul_le_mul_of_nonneg_right hu hb,mul_le_mul_of_nonneg_right hv ha]
  have hr : 5*X*(2*X+3)*C ≤ 2*X*(5*X+9)*D := by
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 5*X+9 by linarith only [hx]),
      mul_le_mul_of_nonneg_right hx hc,hc]
  apply le_of_mul_le_mul_left _ (show 0 < 5*X by linarith only [hx])
  linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ X*D from
      mul_nonneg (by linarith only [hx]) hd)]

end Seven

end Patterns.Weighted.AxisFlow
