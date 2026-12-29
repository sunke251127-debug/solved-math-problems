import Patterns.AxisFlowTransportWindowChange

/-!
# An upper bound for the change of the window

Combine the two-endpoint ratio estimate with removal of a free
part. Exactly one unused fraction remains.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_span (hp : 2 ≤ p) (hs : 1 ≤ s) (q : ℕ) (hb : p-1+b=t+1) :
    ((s:ℝ)+1)*(windowShare p (s+1) q t-windowShare p (s+1) q (t+1))*
        boxes p (s+1) (q+1) t ≤
      (p:ℝ)*(p-1:ℝ)*(1-boxRatio p (s+1) q (t+1))*boxes p s q b := by
  have hp' : 1 ≤ p := by omega
  have hh := box_ratio_span hp' (by omega : 2 ≤ s+1) q b (p-1)
  rw [show b+(p-1)=t+1 by omega,Nat.cast_sub hp'] at hh
  push_cast at hh
  have he := box_ratio_added hp' (Nat.le_succ q) (s+1) (t+1)
  rw [mul_assoc,window_change hp' (s+1) q hb]
  linarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (p:ℝ)*boxes p (s+1) q b from mul_nonneg (by positivity) (boxes_nn _ _ _ _)),
    mul_le_mul_of_nonneg_left he (show 0 ≤ ((s:ℝ)+1)*p*boxes p (s+1) q b from
      mul_nonneg (by positivity) (boxes_nn _ _ _ _)),
    congrArg (fun y => (p:ℝ)*(p-1:ℝ)*(1-boxRatio p (s+1) q (t+1))*y)
      (box_loss_mul hp' s q b)]

end Patterns.Weighted.AxisFlow
