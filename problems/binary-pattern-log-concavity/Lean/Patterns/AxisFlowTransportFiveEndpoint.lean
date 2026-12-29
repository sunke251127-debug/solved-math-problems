import Patterns.AxisFlowTransportFiveWindow

/-!
# Two bounds on the excluded endpoint

The linear estimate follows from pairing the window ends.
The quadratic one uses all five summands.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveEnd (s q t : ℕ) := 5*hitLag 4 (boxes 5 s (q-1)) t

theorem five_end_nn (s q t : ℕ) : 0 ≤ fiveEnd s q t :=
  mul_nonneg (by norm_num) (lag_nn (boxes_nn _ _ _) _ _)

theorem five_end_linear (hq : 1 ≤ q) (s t : ℕ) :
    (s:ℝ)*fiveEnd s q t ≤ 1/2*t*boxes 5 s q t := by
  have he := endpoint_bound (by decide : 1 ≤ 5) s (q-1) t
  rw [Nat.sub_add_cancel hq,show (5:ℕ)-1=4 by decide] at he
  push_cast at he
  unfold fiveEnd
  linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t)
    (lag_nn (boxes_nn 5 s (q-1)) 4 t)]

theorem five_end_square (hq : 1 ≤ q) (s t : ℕ) :
    (s:ℝ)^2*fiveEnd s q t ≤ 9/50*(t:ℝ)^2*boxes 5 s q t := by
  by_cases ht : 4 ≤ t
  · have he := five_window ht s (q-1)
    rw [Nat.sub_add_cancel hq] at he
    rw [fiveEnd,hitLag,if_pos ht]
    linarith only [mul_le_mul_of_nonneg_right (five_sum_scale (by omega : 0 < t) s)
        (boxes_nn 5 s (q-1) (t-4)),
      mul_le_mul_of_nonneg_left he (sq_nonneg (t:ℝ))]
  rw [fiveEnd,hitLag,if_neg ht,mul_zero,mul_zero]
  exact mul_nonneg (by positivity) (boxes_nn _ _ _ _)

end Patterns.Weighted.AxisFlow
