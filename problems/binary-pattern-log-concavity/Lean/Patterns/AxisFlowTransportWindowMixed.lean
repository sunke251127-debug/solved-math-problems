import Patterns.AxisFlowTransportWindowAdjacent

/-!
# A mixed product of a level and a share

At the two adjacent indices, one level is at least s and the
other at most twice s. Use the comparison of shares once.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_mixed (hp : 1 ≤ p) (hs : 2 ≤ s) (hq : q+2 ≤ s) (t : ℕ) :
    windowLevel p s q (t+1)*windowShare p (s+1) (q-1) t ≤
      4*windowLevel p (s+1) q t*windowShare p s (q-1) (t+1) := by
  have hs' : 1 ≤ s := by omega
  have he : windowLevel p s q (t+1) ≤ 2*windowLevel p (s+1) q t := by
    have hw := window_level_lower hp (by omega : 1 ≤ s+1) q t
    rw [Nat.cast_succ] at hw
    linarith only [hw,window_level_le p s q (t+1),
      show (q:ℝ) ≤ s by exact_mod_cast (by omega : q ≤ s)]
  have hn := (window_level_nn hp hs' q (t+1)).trans he
  linarith only [mul_le_mul he (window_share_half hp hs hq t)
    (window_share_nn hp (by omega) _ _) hn]

end Patterns.Weighted.AxisFlow
