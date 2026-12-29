import Patterns.AxisFlowUlcRestore

/-!
# When no bounded factors remain at the right endpoint

The last count has no marked contribution. Compare the odds of
the two preceding rows and absorb the extra multiplier in the
central square.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem blend_odds (hp : 1 ≤ p) (s q t : ℕ) (x : ℝ) :
    hitBlend p s q x (t+1) = (1+x*hitOdds p s q t)*boxes p s (q+1) t := by
  rw [blend_eval,prior,add_mul,one_mul,mul_assoc,odds_times hp,add_comm]

theorem last_odds (hx : 0 ≤ x) (hy : 1 ≤ y) (hl : L = y*x)
    (hc : A ≤ 3*B) :
    1+L*A ≤ 3/2*y*(1+x*B)^2 := by
  subst L
  have hn : 0 ≤ y := by linarith
  linarith only [hy,mul_le_mul_of_nonneg_left hc (mul_nonneg hn hx),
    show 0 ≤ y*x^2*B^2 by positivity]

theorem blend_last (hp : 2 ≤ p) (hs : 7 ≤ s) (hx : 0 ≤ x)
    (hy : 1 ≤ y) (hl : L = y*x) (t : ℕ) :
    hitBlend p s 3 L (p-2+(p-2+t)+1) * boxes p s 0 t ≤
      3/2*y*shiftCost s * hitBlend p s 1 x (p-2+t+1)^2 := by
  have h : 1 ≤ p := by omega
  rw [blend_odds h,blend_odds h]
  have hc := odds_three h (show p-2+t ≤ p-2+(p-2+t) by omega) (show 5 ≤ s by omega)
  have he := last_odds hx hy hl hc
  have hn : 0 ≤ y := by linarith
  have hm := mul_le_mul he (box_shift_bound hp hs 0 t)
    (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _)) (by positivity)
  linarith only [hm]

end Patterns.Weighted.AxisFlow
