import Patterns.AxisFlowPivotPrice

/-!
# Normalized rate across one move

The gains from the two levels compensate for the change
in the geometric price, uniformly from width seven.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

theorem cover (hp : 7 ≤ p) (hs : 4 ≤ s)
    (hq : q+2 ≤ s) (t : ℕ) :
    windowLevel p (s+1) q t*windowPrice p s q t ≤
      (windowLevel p (s+1) q t+(5/(p:ℝ))*windowShare p (s+1) (q-1) t)*
        windowPrice p s (q+2) (t+(p-2)) := by
  have hp' : 1 ≤ p := by omega
  have hs' : 1 ≤ s+1 := by omega
  have hn := add_nonneg (window_level_nn hp' hs' q t) (mul_nonneg (show 0 ≤ 5/(p:ℝ) by positivity)
    (window_share_nn hp' hs' (q-1) t))
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_right (window_price_delay (by omega : 2 ≤ p)
      (by omega : 1 ≤ s) q t) hn,
    mul_le_mul_of_nonneg_left (allowance hp hs hq t) (window_price_pos hp' s q t).le]

theorem move (hp : 7 ≤ p) (hs : 4 ≤ s)
    (hq : q+3 ≤ s) (t : ℕ) :
    ((t:ℝ)+1)*(t+2)*scoreRate p (s-1) q t ≤
      (((t+(p-2):ℕ):ℝ)+1)*(((t+(p-2):ℕ):ℝ)+2)*scoreRate p (s-1) (q+2) (t+(p-2)) := by
  have hp' : 1 ≤ p := by omega
  have hs' : 1 ≤ s := by omega
  rw [← window_factor hp' hs',← window_factor hp' hs',mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (cover hp hs (by omega : q+2 ≤ s) t)
    (window_level_nn hp' hs' q (t+1)))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (growth hp hs hq t)
    (window_price_pos hp' _ _ _).le

end WindowSlope

end Patterns.Weighted.AxisFlow
