import Patterns.AxisFlowTransportFiveEndpoint

/-!
# A weighted moment with explicit loss

A common multiplier X allows the three successive steps to
use the same quadratic loss with different linear corrections.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveLoss (L T : ℝ) := 9/25*T^2+L*T

theorem five_loss_nn (hl : 0 ≤ L) (ht : 0 ≤ x) : 0 ≤ fiveLoss L x := by
  unfold fiveLoss
  positivity

theorem five_weighted (hs : 1 ≤ s) (hq : 1 ≤ q)
    (hl : 0 ≤ L) (he : X*q ≤ 2*(s:ℝ)^2+2*L*s) (t : ℕ) :
    (X*((s:ℝ)+q)-fiveLoss L t)*boxes 5 s q t ≤
      X*((t:ℝ)+1)*boxes 5 (s-1) q (t+1) := by
  have hh := boxes_step_moment (by decide : 1 ≤ 5) hs q t
  rw [show (5:ℕ)-1=4 by decide] at hh
  push_cast at hh
  have hm : X*q*fiveEnd s q t ≤ fiveLoss L t*boxes 5 s q t := by
    rw [fiveLoss]
    linarith only [mul_le_mul_of_nonneg_right he (five_end_nn s q t),
      five_end_square hq s t,mul_le_mul_of_nonneg_left (five_end_linear hq s t) hl]
  unfold fiveEnd at hm
  linarith only [hm,congrArg (fun y : ℝ => X*y) hh]

end Patterns.Weighted.AxisFlow
