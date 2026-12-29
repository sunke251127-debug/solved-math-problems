import Patterns.AxisFlowTransportWindowAllowance

/-!
# Combining the upper level and the price

The quarter of the first gain is included in the upper factor.
This covers the price at the full displacement.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_cover (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s)
    (hq : q+2 ≤ s) (t : ℕ) :
    windowLevel p (s+1) q t*windowPrice p s q t ≤
      (windowLevel p (s+1) q t+windowMargin p s*windowShare p (s+1) (q-1) t)*
        windowPrice p s (q+2) (t+(p-2)) := by
  have hp' : 1 ≤ p := by omega
  have hs' : 1 ≤ s+1 := by omega
  have hn := add_nonneg (window_level_nn hp' hs' q t) (mul_nonneg (window_margin_nn hs p)
    (window_share_nn hp' hs' (q-1) t))
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_right (window_price_delay (by omega : 2 ≤ p)
      (by omega : 1 ≤ s) q t) hn,
    mul_le_mul_of_nonneg_left (window_allowance hp hu hs hq t) (window_price_pos hp' s q t).le]

end Patterns.Weighted.AxisFlow
