import Patterns.AxisFlowPivotSixCubic

/-!
# Cancel the length multiplier using the placement ratio

Retaining q divided by q plus the distance of the hit
counts yields the required gain in the distortion bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

def ahead (Q T D : ℝ) := (Q/(Q+D))*moveFactor T (4*D)

theorem ahead_eq (hq : 0 < X) (hd : 1 ≤ Y) (ht : 0 ≤ x) :
    ahead X x Y = 4*X*((x+4*Y+1)*(x+4*Y+2))/((4*X+4*Y)*((x+1)*(x+2))) := by
  have h : 0 < Y := by linarith
  unfold ahead moveFactor
  field_simp

theorem discount (hq : 0 < X) (hd : 1 ≤ Y) (ht : 0 ≤ x)
    (hh : 1 ≤ ahead X x Y) :
    (ahead X x Y-1)^2*multiplier X x ≤ moveCost x (4*Y)*ahead X x Y := by
  have h : 0 < Y := by linarith
  rw [ahead_eq hq hd ht] at hh ⊢
  unfold moveCost
  rw [mul_assoc ((x+1)*(x+2))]
  exact ratio (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by ring) hh (penalty hq hd ht)

theorem price (hq : 0 < X) (hd : 1 ≤ Y) (ht : 0 ≤ x)
    (hh : 1 ≤ ahead X x Y) :
    (ahead X x Y-1)^2 ≤ (Y^2*(moveCost x 4/multiplier X x))*ahead X x Y := by
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (mult_pos hq ht)]
  exact (discount hq hd ht hh).trans
    (mul_le_mul_of_nonneg_right (move_scale ht (by norm_num : (0:ℝ) ≤ 4) hd)
      (zero_le_one.trans hh))

end SixMoment

end Patterns.Weighted.AxisFlow
