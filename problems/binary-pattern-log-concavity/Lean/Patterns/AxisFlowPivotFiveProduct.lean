import Patterns.AxisFlowPivotFiveBoost

/-!
# Growth of the product of the two adjacent levels

Each level gains at least 3/2 and starts below twice the score
parameter. The price loses at most one tenth divided by s+2.
Multiplying these inequalities retains a gain of 7/(5s).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

theorem early_price (ht : 2*t ≤ s) (q : ℕ) :
    (10*((s:ℝ)+2)-1)*windowPrice 5 (s+1) q t ≤
      10*((s:ℝ)+2)*windowPrice 5 (s+1) (q+2) (t+3) := by
  have hp : 1 ≤ 5 := by decide
  have he := window_price_delay (by decide : 2 ≤ 5) (by omega : 1 ≤ s+1) q t
  rw [Nat.cast_succ,show (5:ℕ)-2=3 by decide] at he
  have hh : windowLast 5 (s+1) (q-1) t ≤ 1/10 := by
    rw [window_last_eq hp]
    linarith only [early_share (by omega : 1 ≤ s+1) (by omega : 2*t ≤ s+1) (q-1),
      mul_nonneg (box_ratio_nonneg hp (s+1+1) (q-1+1) t)
        (sub_nonneg.mpr (window_share_le 5 (s+1) (q-1) t))]
  linarith only [he,mul_le_mul_of_nonneg_left hh (window_price_pos hp (s+1) q t).le]

theorem early_product (hs : 0 < X) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : A ≤ 2*X) (hv : B ≤ 2*X)
    (he : (10*(X+2)-1)*C ≤ 10*(X+2)*D) :
    (5*X+7)*(A*B*C) ≤ 5*X*((A+3/2)*(B+3/2)*D) := by
  have hh : (2*X+3)*(A*B) ≤ 2*X*((A+3/2)*(B+3/2)) := by
    linarith only [hs,mul_le_mul_of_nonneg_right hu hb,mul_le_mul_of_nonneg_right hv ha]
  have hr : 2*(X+2)*(5*X+7)*C ≤ 5*(X+2)*(2*X+3)*D := by
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*X+3 by positivity),hc]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(X+2) by positivity)
  linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ (X+2)*D by positivity)]

end FiveMoment

end Patterns.Weighted.AxisFlow
