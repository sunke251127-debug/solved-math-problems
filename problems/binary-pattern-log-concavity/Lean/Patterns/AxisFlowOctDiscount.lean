import Patterns.AxisFlowOctPenalty

/-!
# The improved price of a forward comparison

The normalized excess is bounded by the squared
distance times the discounted price of one move.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

theorem discount (hb : 1 ≤ L) (hl : L ≤ 7) (hq : 0 < X) (hd : 1 ≤ Y) (ht : 0 ≤ x)
    (hh : 1 ≤ ahead L X x Y) :
    (ahead L X x Y-1)^2*multiplier X x ≤ moveCost x (L*Y)*ahead L X x Y := by
  have h : 0 < Y := by linarith
  have h' : 0 < L := by linarith
  rw [ahead_eq hb hq hd ht] at hh ⊢
  unfold moveCost
  rw [mul_assoc ((x+1)*(x+2))]
  exact SixMoment.ratio (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by ring) hh (penalty hb hl hq hd ht)

theorem price (hb : 1 ≤ L) (hl : L ≤ 7) (hq : 0 < X) (hd : 1 ≤ Y) (ht : 0 ≤ x)
    (hh : 1 ≤ ahead L X x Y) :
    (ahead L X x Y-1)^2 ≤ (Y^2*(moveCost x L/multiplier X x))*ahead L X x Y := by
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (mult_pos hq ht)]
  exact (discount hb hl hq hd ht hh).trans
    (mul_le_mul_of_nonneg_right (move_scale ht (by linarith : (0:ℝ) ≤ L) hd)
      (zero_le_one.trans hh))

end EightNine

end Patterns.Weighted.AxisFlow
