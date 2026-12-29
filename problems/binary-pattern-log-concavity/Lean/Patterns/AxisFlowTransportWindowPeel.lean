import Patterns.AxisFlowTransportWindowSpan

/-!
# The window change at the lower free order

The final inequality compares only coefficients of the same
free order on the right.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_peel_bound (hp : 2 ≤ p) (hs : 1 ≤ s) (q : ℕ) (hb : p-1+b=t+1) :
    (s:ℝ)*(windowShare p (s+1) q t-windowShare p (s+1) q (t+1))*
        boxes p (s+1) (q+1) t ≤
      (p:ℝ)*(p-1:ℝ)*(1-boxRatio p s q t)*boxes p s q b := by
  have hp' : 1 ≤ p := by omega
  have hx : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp')
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left (window_span hp hs q hb)
      (Nat.cast_nonneg (α:=ℝ) s),
    mul_le_mul_of_nonneg_right (box_ratio_peel hp' hs q t)
      (show 0 ≤ (p:ℝ)*(p-1:ℝ)*boxes p s q b from
        mul_nonneg (by positivity) (boxes_nn _ _ _ _))]

end Patterns.Weighted.AxisFlow
