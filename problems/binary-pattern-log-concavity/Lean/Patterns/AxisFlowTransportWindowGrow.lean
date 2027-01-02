import Patterns.AxisFlowTransportWindowMarginLower

/-!
# Growth of the two moment factors

Use the mixed comparison to convert a quarter of the lower
level's gain into a relative gain in the upper level.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_grow (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s) (hq : q+2 ≤ s) (t : ℕ) :
    windowLevel p s q (t+1)*(windowLevel p (s+1) q t+
      windowMargin p s*windowShare p (s+1) (q-1) t) ≤
    windowLevel p s (q+2) (t+(p-2)+1)*windowLevel p (s+1) (q+2) (t+(p-2)) := by
  have hp' : 1 ≤ p := by omega
  have hs' : 1 ≤ s := by omega
  have hv : 1 ≤ s+1 := by omega
  have hg := window_gain_nn hs p
  have hc : 0 ≤ 2-windowCost p := by linarith only [(window_cost_range p).2]
  have h₁ := window_share_nn hp' hs' (q-1) (t+1)
  have h₂ := window_share_nn hp' hv (q-1) t
  have ha := mul_le_mul (window_first_gain hp hu hs hq t) (window_second_gain hp hu hs hq t)
    (add_nonneg (window_level_nn hp' hv _ _) (mul_nonneg hc h₂))
    (window_level_nn hp' hs' _ _)
  rw [windowMargin]
  linarith only [ha,mul_le_mul_of_nonneg_left (window_mixed hp' (by omega) hq t) hg,
    mul_nonneg (mul_nonneg hg h₁) (mul_nonneg hc h₂)]

end Patterns.Weighted.AxisFlow
