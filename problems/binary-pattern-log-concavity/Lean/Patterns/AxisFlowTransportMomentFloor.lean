import Patterns.AxisFlowTransportMomentPoly

/-!
# A uniform polynomial estimate for the previous-entry ratio

The normalized lower bound is independent of the width from
eleven onwards. Its two inputs are s+q and the residual length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem moment_floor (hp : 11 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    ((p:ℝ)-2)^2*momentPoly ((s:ℝ)+q) t ≤
      ((t:ℝ)+1)*(t+2)*(t+3)*prevRate p s q t := by
  have hp' : 10 ≤ p := by omega
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := moment_combine hx (Nat.cast_nonneg (α:=ℝ) t)
    (moment_first hp' hs hq hr t) (moment_second hp' hs hq hr t)
    (moment_third hp' hs hq hr t)
  rw [prevRate,← mul_div_assoc,le_div_iff₀ (boxes_pos (by omega : 1 ≤ p) _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ((p:ℝ)-2)),
    mul_le_mul_of_nonneg_left (moment_prefix hp hs q t)
      (show 0 ≤ ((t:ℝ)+1)*(t+2)*(t+3) by positivity)]

end Patterns.Weighted.AxisFlow
