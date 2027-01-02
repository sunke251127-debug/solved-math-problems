import Patterns.AxisFlowTransportIteration

/-!
# A one-step bound in the direction of decreasing ratios

The loss from a shift of length two is controlled by the same
advance inequality as in the reverse direction. The upper growth
bound then reduces the loss to four times the current ratio.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem box_ratio_floor (hp : 1 ≤ p) (s q t : ℕ) :
    ((t:ℝ)+1)*(1-boxRatio p s q (t+1)) ≤
      ((s:ℝ)+q)*boxRatio p s q (t+1) := by
  apply le_of_mul_le_mul_right _ (boxes_pos hp s q (t+1))
  rw [mul_assoc,sub_mul,one_mul,mul_assoc _ (boxRatio _ _ _ _),box_ratio_mul hp,prior]
  linarith only [boxes_top p s q t]

theorem box_ratio_next_nn (hp : 1 ≤ p) (s q t : ℕ) : 0 ≤ boxRatio p s q (t+1) := by
  rw [box_ratio_eval,prior]
  exact div_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _)

theorem box_ratio_drop (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q ≤ s+2) (t : ℕ) :
    ((t:ℝ)+1)*boxRatio p s q (t+3) ≤
      ((t:ℝ)+5)*boxRatio p (s+1) (q+1) (t+1) := by
  have he := box_advance hp hs q (t+1)
  have hh := box_ratio_floor hp (s+1) (q+1) t
  rw [Nat.cast_succ,Nat.cast_succ] at hh
  have hd : (q:ℝ) ≤ s+2 := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+2 by positivity)
  linarith! only [mul_le_mul_of_nonneg_left he (show 0 ≤ (t:ℝ)+1 by positivity),hh,
    mul_le_mul_of_nonneg_right hd (box_ratio_next_nn hp (s+1) (q+1) t)]

end Patterns.Weighted.AxisFlow
