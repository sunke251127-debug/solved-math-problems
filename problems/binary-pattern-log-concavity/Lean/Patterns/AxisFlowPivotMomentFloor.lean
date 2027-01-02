import Patterns.AxisFlowPivotMomentPoly

/-!
# The preceding hit coefficient from width eighteen

Use only the first four terms of the nonnegative convolution.
No division by the lower polynomial is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideMoment

theorem floor_bound (hp : 18 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    ((p:ℝ)-2)^2*poly ((s:ℝ)+q) t ≤
      ((t:ℝ)+1)*(t+2)*(t+3)*prevRate p s q t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := combine hx (Nat.cast_nonneg (α:=ℝ) t)
    (first_step hp hs hq hr t) (next_step hp hs hq hr t)
    (last_step hp hs hq hr t)
  rw [prevRate,← mul_div_assoc,le_div_iff₀ (boxes_pos (by omega : 1 ≤ p) _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ((p:ℝ)-2)),
    mul_le_mul_of_nonneg_left (four_terms hp hs q t)
      (show 0 ≤ ((t:ℝ)+1)*(t+2)*(t+3) by positivity)]

end WideMoment

end Patterns.Weighted.AxisFlow
