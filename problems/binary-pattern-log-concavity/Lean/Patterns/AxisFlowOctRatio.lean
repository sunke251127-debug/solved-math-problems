import Patterns.AxisFlowOctPoly

/-!
# Polynomial bound for the previous-hit ratio

The polynomial is expressed in the total number of slots
and the length measured from the first feasible index.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

theorem floor_bound (hp : 8 ≤ p) (hu : p ≤ 9) (hs : 4 ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    ((p:ℝ)-2)^2*poly ((s:ℝ)+q) t ≤
      180*((t:ℝ)+1)*(t+2)*(t+3)*(t+4)*prevRate p s q t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := combine hx (Nat.cast_nonneg (α:=ℝ) t)
    (first_step hp hs hq hr t) (second_step hp hs hq hr t)
    (third_step hp hs hq hr t) (fourth_step hp hs hq hr t)
  rw [prevRate,← mul_div_assoc,le_div_iff₀ (boxes_pos (by omega : 1 ≤ p) _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ((p:ℝ)-2)),
    mul_le_mul_of_nonneg_left (five_terms hp hu hs q t)
      (show 0 ≤ ((t:ℝ)+1)*(t+2)*(t+3)*(t+4) by positivity)]

def check (X Y : ℝ) : Prop :=
  6075*(X-1)*(X+1)^2*(2*Y+9)^2*(Y+3)*(Y+4) ≤
    (Y+7)*(Y+8)*(19*X+8*Y+3)*poly X Y

end EightNine

end Patterns.Weighted.AxisFlow
