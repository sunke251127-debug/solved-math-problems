import Patterns.AxisFlowTransportSixth

/-!
# A fourth-order estimate for the preceding-hit rate

Keep the last term of the triangle and iterate the one-step trade.
The result is uniform in the number of bounded parts already present.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem sixth_scale (hp : 7 ≤ p) (hs : 75 ≤ s) : 456 ≤ boxScale p s := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hs' : (75:ℝ) ≤ s := by exact_mod_cast hs
  unfold boxScale
  nlinarith

theorem sixth_floor (hp : 7 ≤ p) (hs : 75 ≤ s) (q t : ℕ) :
    9/2000*boxScale p s^4 ≤ ((t:ℝ)+1)*(t+2)*(t+3)*(t+4)*prevRate p s q t := by
  have hp' : 1 ≤ p := by omega
  have he := mul_le_mul_of_nonneg_right (sixth_coefficient hp hs) (boxes_nn p s q t)
  have hh := mul_le_mul_of_nonneg_left (tail_trade_four (by omega : 4 ≤ s) p q t)
    (Nat.cast_nonneg (α:=ℝ) (p.choose 6))
  have hu := mul_le_mul_of_nonneg_left (boxes_fifth (by omega : 6 ≤ p) (by omega : 5 ≤ s) q t)
    (show 0 ≤ ((t:ℝ)+1)*(t+2)*(t+3)*(t+4) by positivity)
  rw [prevRate,← mul_div_assoc,le_div_iff₀ (boxes_pos hp' _ _ _)]
  linarith only [he,hh,hu]

end Patterns.Weighted.AxisFlow
