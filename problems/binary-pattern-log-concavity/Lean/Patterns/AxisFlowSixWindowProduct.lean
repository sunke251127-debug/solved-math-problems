import Patterns.AxisFlowSixWindowLevel

/-!
# Combining the two gains at width six

Both levels are at most X. Each gains 13/20, enough to pay the price change.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

theorem product (hx : 6 ≤ X) (hy : X ≤ 2*Y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : A ≤ X) (hv : B ≤ X)
    (he : (100*Y-11)*C ≤ 100*Y*D) :
    (X+1)*(A*B*C) ≤ X*((A+13/20)*(B+13/20)*D) := by
  have hl : (50*X-11)*C ≤ 50*X*D := by
    rcases le_total C D with h|h
    · linarith only [hc,mul_le_mul_of_nonneg_left h (show 0 ≤ X by linarith only [hx])]
    linarith only [he,mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h)]
  have hh : (10*X+13)*(A*B) ≤ 10*X*((A+13/20)*(B+13/20)) := by
    linarith only [hx,mul_le_mul_of_nonneg_right hu hb,mul_le_mul_of_nonneg_right hv ha]
  have hr : 10*X*(X+1)*C ≤ X*(10*X+13)*D := by
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 10*X+13 by linarith only [hx]),
      mul_le_mul_of_nonneg_right hx hc,hc]
  apply le_of_mul_le_mul_left _ (show 0 < 10*X by linarith only [hx])
  linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ X*D from
      mul_nonneg (by linarith only [hx]) hd)]

end SixWindow

end Patterns.Weighted.AxisFlow
