import Patterns.AxisFlowTransportSixFirst

/-!
# A quadratic endpoint estimate at width five

Compare the four steps from the last term of a window with
a geometric progression. Only a quartic inequality is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveSum (x : ℝ) := 1+(1+x)+(1+x)^2+(1+x)^3+(1+x)^4

theorem five_sum_floor (hx : 0 ≤ x) : 250*x^2 ≤ 9*fiveSum x := by
  have he : 0 ≤ (x-7/5)^2*(9*x^2+70*x+18) := by positivity
  rw [← sub_nonneg]
  apply le_trans he
  rw [← sub_nonneg,fiveSum]
  ring_nf
  positivity

theorem five_sum_scale (ht : 0 < t) (s : ℕ) :
    250*(s:ℝ)^2 ≤ 9*(t:ℝ)^2*fiveSum ((s:ℝ)/t) := by
  have he := five_sum_floor (by positivity : 0 ≤ (s:ℝ)/t)
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg (t:ℝ))
  have hn : (t:ℝ)^2*((s:ℝ)/t)^2 = (s:ℝ)^2 := by
    rw [← mul_pow,mul_comm,div_mul_cancel₀ _ (by positivity : (t:ℝ) ≠ 0)]
  linarith only [hh,hn]

end Patterns.Weighted.AxisFlow
