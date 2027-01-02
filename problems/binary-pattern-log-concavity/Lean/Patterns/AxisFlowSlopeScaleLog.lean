import Patterns.AxisFlowSlopeCurve

/-!
# Controlling logarithmic growth by the square root of the score

The tangent to the logarithm at two billion applies
on the entire remaining half-line.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem slope_log_bound (hl : 10^9 ≤ l) : Real.log (2*l) ≤ 22*l/10^9 := by
  have hp : 0 < l := by linarith only [hl]
  have he : Real.log (2*10^9) ≤ 22 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith only [Real.exp_one_gt_d9] : (27:ℝ)/10 ≤ Real.exp 1) 22
    rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at ht
    linarith only [ht]
  have hu := Real.log_le_sub_one_of_pos (show 0 < 2*l/(2*10^9) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hu
  linear_combination he + hu + (21/1000000000)*hl

theorem slope_scale_lower (hk : 1000000000000000000 ≤ c.k) : 10^9 ≤ saddleScale c := by
  have ht : (1000000000000000000:ℝ) ≤ slotsAt c := by exact_mod_cast hk.trans (slot_range c).1
  apply le_of_sq_le_sq _ (saddle_scale_pos c).le
  rw [saddle_scale_sq]
  linarith only [ht]

theorem slope_log_score (hk : 1000000000000000000 ≤ c.k) :
    Real.log ((c.k:ℝ)+2) ≤ 44*saddleScale c/10^9 := by
  have hl := slope_scale_lower hk
  have hn : (c.k:ℝ) ≤ slotsAt c := Nat.cast_le.mpr (slot_range c).1
  have hh : (1000000000000000000:ℝ) ≤ c.k := by exact_mod_cast hk
  have ht : (c.k:ℝ)+2 ≤ (2*saddleScale c)^2 := by
    rw [mul_pow,saddle_scale_sq]
    linarith only [hn,hh]
  have he := Real.log_le_log (by positivity) ht
  rw [Real.log_pow,Nat.cast_ofNat] at he
  linarith only [he,slope_log_bound hl]

end Patterns.Weighted.AxisFlow
