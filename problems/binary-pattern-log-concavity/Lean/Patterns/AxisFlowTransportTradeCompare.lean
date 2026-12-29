import Patterns.AxisFlowTransportRateTrade

/-!
# Comparison with improved right-hand factors

Allow any positive lower factor for the second ratio.
The earlier estimate for the numerator is unchanged.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem trade_compare (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : 1 ≤ q) (hU : 0 < U)
    (he : U*(U+1) ≤ ((v:ℝ)+1)*(v+2)*scoreRate p s u v)
    (hv : (v:ℝ)+1 ≤ X)
    (hh : rateHead p s q t*X*(X+1) ≤ y*U*(U+1)*(t+1)*(t+2)) :
    scoreRate p (s-1) (q-1) t ≤ y*scoreRate p s u v := by
  have hp' := score_rate_pos hp (s-1) (q-1) t
  have hH := rate_head_bound hp hs hq t
  have hH' : 0 < rateHead p s q t := lt_of_lt_of_le (by positivity) hH
  have hx : 0 < X := by linarith
  have hy : 0 ≤ y := by
    by_contra! hneg
    have hl := mul_neg_of_neg_of_pos hneg (show 0 < U*(U+1)*(t+1)*(t+2) by positivity)
    linarith only [hl,hh,show 0 ≤ rateHead p s q t*X*(X+1) by positivity]
  have hu := mul_le_mul hv (show (v:ℝ)+2 ≤ X+1 by linarith) (by positivity) hx.le
  have hr := he.trans
    (mul_le_mul_of_nonneg_right hu (score_rate_pos hp s u v).le)
  apply le_of_mul_le_mul_left _ (show 0 < ((t:ℝ)+1)*(t+2)*X*(X+1) by positivity)
  linarith only [mul_le_mul_of_nonneg_right hH (show 0 ≤ X*(X+1) by positivity),
    mul_le_mul_of_nonneg_right hh (score_rate_pos hp s u v).le,
    mul_le_mul_of_nonneg_left hr (show 0 ≤ y*((t:ℝ)+1)*(t+2) by positivity)]

end Patterns.Weighted.AxisFlow
