import Patterns.AxisFlowTransportMomentShort

/-!
# Slot factors in the two comparisons

The square of the difference in slot counts is at least one.
This bounds both the product in the length test and the ratio
of the binomial factors in the short test.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem moment_slots (hs : k ≤ s) (hq : q+1 ≤ k) :
    4*(((k:ℝ)+1)*(q+1)) ≤ ((s:ℝ)+q+1)*(s+q+3) := by
  have hh : 1 ≤ (s:ℝ)-q := by
    linarith only [show (q:ℝ)+1 ≤ s by exact_mod_cast (hq.trans hs)]
  have he : (k:ℝ) ≤ s := by exact_mod_cast hs
  linarith only [pow_le_pow_left₀ (by norm_num) hh 2,
    mul_le_mul_of_nonneg_right he (show 0 ≤ (q:ℝ)+1 by positivity)]

theorem moment_slots_short (hs : k ≤ s) (hq : q+1 ≤ k) :
    ((k:ℝ)+1)*(q+1)*((s:ℝ)+q+5) ≤ ((s:ℝ)+q+1)*(s+1)*(s+2) := by
  have hh : (q:ℝ)+1 ≤ s := by exact_mod_cast (hq.trans hs)
  have he : (k:ℝ) ≤ s := by exact_mod_cast hs
  have hu : ((q:ℝ)+1)*((s:ℝ)+q+5) ≤ ((s:ℝ)+q+1)*(s+2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (s:ℝ)+q+3 by positivity),
      sub_nonneg.mpr hh]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (s:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right he (show 0 ≤ ((q:ℝ)+1)*((s:ℝ)+q+5) by positivity)]

end Patterns.Weighted.AxisFlow
