import Patterns.AxisFlowPivotSixPoly

/-!
# Four consecutive lengths in the preceding coefficient

The width-six convolution yields five terms. Use the
quartic inequality to retain the whole preceding coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

theorem floor_bound (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    poly ((s:ℝ)+q) t ≤ ((t:ℝ)+1)*(t+2)*(t+3)*(t+4)*prevRate 6 s q t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := combine hx (Nat.cast_nonneg (α:=ℝ) t)
    (first_step hs hq hr t) (second_step hs hq hr t)
    (third_step hs hq hr t) (fourth_step hs hq hr t)
  rw [prevRate,← mul_div_assoc,le_div_iff₀ (boxes_pos (by decide : 1 ≤ 6) _ _ _)]
  exact he.trans (mul_le_mul_of_nonneg_left (five_terms hs q t) (by positivity))

end SixMoment

end Patterns.Weighted.AxisFlow
