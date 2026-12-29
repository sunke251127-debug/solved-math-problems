import Patterns.AxisFlowTransportTradeScalar

/-!
# The full product for short words at width nine

The two retained factors bring the cost down to 513.
The polynomial bound pays 580 times eight ninths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 800000 in
theorem nine_short_rate (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ k)
    (hd : 1 ≤ d) (hw : q+2*d ≤ s+1) (ht : t ≤ 9*d+2) (hz : t ≤ 39)
    (hu : q+2*d ≤ u+1) (he : u ≤ s+1) (hv : v+1 ≤ t+7*d) :
    scoreRate 9 (s-1) (q-1) t ≤
      ((d:ℝ)^2*fullCost 9 k s q t (8/9)+1)*scoreRate 9 s u v := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have hl := nine_line_pos hx (by exact_mod_cast hz : (t:ℝ) ≤ 39)
  have hh : 0 < (s:ℝ)+q-1 := by linarith only [hx]
  refine trade_compare (by decide) (by omega) hq hl
    (nine_right (hr.trans hs) hd ht hu he hv hl)
    (by exact_mod_cast hv : (v:ℝ)+1 ≤ (t:ℝ)+7*d) (trade_scalar hl ?_)
  linarith only [mul_le_mul_of_nonneg_left (nine_head (by omega) hq hd hw ht)
      (show 0 ≤ ((k:ℝ)+1)*(q+1) by positivity),
    mul_le_mul_of_nonneg_right (nine_short_slots hk hs hq hr hz) (sq_nonneg (d:ℝ)),
    show 0 ≤ ((k:ℝ)+1)*(q+1)*((s:ℝ)+q-1)*(s+q)*(d:ℝ)^2 by positivity]

end Patterns.Weighted.AxisFlow
