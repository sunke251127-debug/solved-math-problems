import Patterns.AxisFlowTransportWindowPriceChange

/-!
# The missing step in the price comparison

After adding two bounded parts the available displacement is
p−2. Control the missing step using the ordinary window share.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_price_loss (hp : 2 ≤ p) (hs : 1 ≤ s) (q : ℕ) (hb : p+b=t+1) :
    ((s:ℝ)+1)*(windowPrice p s q (t+1)-windowPrice p s q t) ≤
      windowPrice p s q (t+1)*(1-boxRatio p (s+1) q (t+1))*(1-windowShare p s q t) := by
  have hp' : 1 ≤ p := by omega
  have hr := box_ratio_span hp' (by omega : 2 ≤ s+1) q b p
  rw [show b+p=t+1 by omega,Nat.cast_succ] at hr
  have hh := window_share_mul hp' s q t
  rw [show t=p-1+b by omega,lag_add,show p-1+b=t by omega] at hh
  have hw := window_price_pos hp' s q (t+1)
  apply le_of_mul_le_mul_right _ (boxes_pos hp' s (q+1) t)
  rw [mul_assoc,window_price_change hp' s q hb]
  linarith only [mul_le_mul_of_nonneg_left hr
      (mul_nonneg hw.le (boxes_nn p (s+1) q b)),
    congrArg (fun y => windowPrice p s q (t+1)*(p:ℝ)*(1-boxRatio p (s+1) q (t+1))*y)
      (box_loss_mul hp' s q b),
    congrArg (fun y => windowPrice p s q (t+1)*(1-boxRatio p (s+1) q (t+1))*y) hh]

end Patterns.Weighted.AxisFlow
