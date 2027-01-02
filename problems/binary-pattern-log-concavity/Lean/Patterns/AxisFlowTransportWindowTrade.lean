import Patterns.AxisFlowTransportWindowFactor

/-!
# A free part in the triangular sum

Apply the ordinary coefficient inequality at each earlier
length and then add with the positive triangular weights.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_lag_trade (p s q t i : ℕ) :
    ((s:ℝ)+1)*hitLag i (boxes p (s+1) q) t ≤
      ((t:ℝ)+1)*hitLag i (boxes p s q) (t+1) := by
  by_cases hi : i ≤ t
  · rw [hitLag,hitLag,if_pos hi,if_pos (by omega : i ≤ t+1),show t+1-i=t-i+1 by omega]
    apply le_trans (trade p s q (t-i)).1
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : t-i+1 ≤ t+1)) (boxes_nn _ _ _ _)
  rw [show hitLag i (boxes p (s+1) q) t = 0 by simp [hitLag,hi],mul_zero]
  exact mul_nonneg (by positivity) (lag_nn (boxes_nn _ _ _) _ _)

theorem window_ramp_trade (p s q t d : ℕ) :
    ((s:ℝ)+1)*windowRamp d (boxes p (s+1) q) t ≤
      ((t:ℝ)+1)*windowRamp d (boxes p s q) (t+1) := by
  rw [windowRamp,windowRamp,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm,mul_left_comm ((t:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left (window_lag_trade p s q t i) (by positivity)

end Patterns.Weighted.AxisFlow
