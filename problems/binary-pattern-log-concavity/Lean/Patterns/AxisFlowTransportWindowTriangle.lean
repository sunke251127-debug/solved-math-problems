import Patterns.AxisFlowTransportWindowPriceDelay

/-!
# A triangular lower estimate at the endpoint

If every included delay is at most d, its coefficient is at
least the coefficient at delay d. The sum of the first m weights
is m times m+1 divided by two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem boxes_lag_le (hi : i ≤ d) (p s q t : ℕ) :
    hitLag d (boxes p s q) t ≤ hitLag i (boxes p s q) t := by
  by_cases h : d ≤ t
  · simp only [hitLag,if_pos h,if_pos (hi.trans h)]
    exact boxes_increasing p s q (by omega)
  rw [show hitLag d (boxes p s q) t = 0 by simp [hitLag,h]]
  exact lag_nn (boxes_nn _ _ _) _ _

theorem window_triangle (hm : m ≤ d+1) (p s q t : ℕ) :
    (m:ℝ)*(m+1)*hitLag d (boxes p s q) t ≤ 2*windowRamp m (boxes p s q) t := by
  induction m with
  | zero => simp [windowRamp]
  | succ m ih =>
    have he := boxes_lag_le (by omega : m ≤ d) p s q t
    rw [window_ramp_succ,Nat.cast_succ]
    linarith only [ih (by omega),mul_le_mul_of_nonneg_left he
      (show 0 ≤ (m:ℝ)+1 by positivity)]

end Patterns.Weighted.AxisFlow
