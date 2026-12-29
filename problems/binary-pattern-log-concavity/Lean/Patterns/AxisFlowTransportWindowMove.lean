import Patterns.AxisFlowTransportWindowCover

/-!
# A normalized comparison at widths five through eight

Two new bounded parts compensate for a displacement of p−2
after the score ratios are multiplied by the two consecutive
length factors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_rate_pair_move (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s)
    (hq : q+2 ≤ s) (t : ℕ) :
    ((t:ℝ)+1)*(t+2)*scoreRate p (s-1) q t ≤
      (((t+(p-2):ℕ):ℝ)+1)*(((t+(p-2):ℕ):ℝ)+2)*scoreRate p (s-1) (q+2) (t+(p-2)) := by
  have hp' : 1 ≤ p := by omega
  have hs' : 1 ≤ s := by omega
  rw [← window_factor hp' hs',← window_factor hp' hs',mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (window_cover hp hu hs hq t)
    (window_level_nn hp' hs' q (t+1)))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (window_grow hp hu hs hq t)
    (window_price_pos hp' _ _ _).le

end Patterns.Weighted.AxisFlow
