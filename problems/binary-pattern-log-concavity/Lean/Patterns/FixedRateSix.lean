import Patterns.FixedRateShape
import Patterns.FixedRateEight

/-!
# The two strict comparisons at the eight-bit transition

The full-degree constant lies strictly between B(12) and B(11).
A square plus nonnegative powers of r−1 gives a rational upper
bound valid over the entire open parameter range.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate

variable {r : ℝ} {K : ℕ}

def sixSum (r : ℝ) := 1+r+r^2+r^3+r^4+r^5

theorem sum_identity (x : ℝ) :
    28*sixSum (x+1)-159*(x+1)^3 =
      (x+1)*(3-11*x)^2+28*x^2*(1+5*x+6*x^2+x^3) := by
  unfold sixSum
  ring

theorem sum_lower (hr : 1 < r) : 159*r^3 ≤ 28*sixSum r := by
  have hx := sub_pos.mpr hr
  have h := sum_identity (r-1)
  rw [sub_add_cancel] at h
  rw [← sub_nonneg,h]
  have hr' := zero_lt_one.trans hr
  positivity

theorem shape_six (hr : 1 < r) : shape 6 r = 4*r^6/(sixSum r)^2 := by
  have hp := pow_gt hr (show 1 ≤ 6 by decide)
  have h := zero_lt_one.trans hr
  have hs : 0 < sixSum r := by unfold sixSum; positivity
  rw [shape,Ratio.spread_eq (by positivity),div_div_eq_mul_div,
    div_eq_div_iff (sq_pos_of_pos (sub_pos.mpr hp)).ne' (by positivity),
    show r^6-1 = (r-1)*sixSum r by unfold sixSum; ring]
  ring

theorem eighth (hr : 1 < r) : shape 6 r < 1/8 := by
  have h := zero_lt_one.trans hr
  have hs : 0 < sixSum r := by unfold sixSum; positivity
  rw [shape_six hr,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [pow_le_pow_left₀ (by positivity) (sum_lower hr) 2,
    show 0 < r^6 by positivity]

theorem twelve_lt : eight 12 < shape 6 (6/5) := by
  norm_num [eight,top,bottom,shape,Ratio.spread]

theorem beats_shapes (hK : K ≤ 11) (hr : 1 < r) :
    shape 6 r < eight (max 6 K) :=
  (eighth hr).trans (eleven hK)

theorem beaten (hK : 12 ≤ K) : eight K < shape 6 (6/5) :=
  (twelve hK).trans_lt twelve_lt

end Patterns.Weighted.FixedRate
