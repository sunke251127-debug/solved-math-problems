import Patterns.AxisFlowShortSlots
import Patterns.AxisFlowSingle

/-!
# The first cutoff for patterns with two or three excess bits

From activity one onward the lower bound is linear, independent
of the word length, score, pattern split and both end bits.
It also applies to the totalized gap at a zero denominator.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {c : Center} {z : ℝ}

theorem short_bound (hp : c.p=2 ∨ c.p=3) (hk : 4 ≤ c.k) (hz : 1 ≤ z) :
    -(2/3*z) ≤ c.gap z := by
  have hz' := zero_le_one.trans hz
  by_cases hi : c.row z c.k = 0
  · rw [Center.gap,hi,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero,sub_zero,mul_one]
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  have hh : -(2/3*z*c.row z c.k^2) ≤ ((c.k:ℝ)+1)*
      (c.row z c.k^2-c.row z (c.k-1)*c.row z (c.k+1)) :=
    word_bound (c.atWeight z hz') hp hz hk c.hn
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hi)
  rw [Center.gap,mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hi)]
  linarith only [hh]

theorem short_large (hp : c.p=2 ∨ c.p=3) (hk : 4 ≤ c.k) (hz : 1 < z) :
    reference 1 1 z < c.gap z := by
  apply lt_of_lt_of_le _ (short_bound hp hk hz.le)
  rw [reference_one le_rfl (zero_le_one.trans hz.le)]
  norm_num [scale,Ray.rate]
  linarith

end Patterns.Weighted.AxisFlow
