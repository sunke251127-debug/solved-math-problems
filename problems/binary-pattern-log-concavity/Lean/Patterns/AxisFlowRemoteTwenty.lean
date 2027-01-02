import Patterns.AxisFlowRemoteMinimum

/-!
# A lower bound uniform through parameter 54

The previous exponent test extends to all small
starting parameters with the slightly smaller
threshold twenty.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem remote_exp_twenty : Real.exp (401/10) ≤ 3*10^17 := by
  have he : Real.exp 1 ≤ 272/100 := by linarith only [Real.exp_one_lt_d9]
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he 40
  rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at hh
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1/10))
    (Real.exp_pos (401/10)).le
  rw [← Real.exp_add,show (-1:ℝ)/10+401/10=40 by norm_num] at hl
  linarith only [hh,hl]

theorem remote_twenty (hy : y ∈ Icc (0:ℝ) 1) (hy' : y ≤ 1/10^12)
    (ht : 0 < t) (he : 1-y=4*t*y) (hp : P ≤ 54)
    (hj : 1000000000000000000 ≤ j) (ho : j%2=1) (ha : 0 ≤ profile P j y)
    (hh : (1-y)*((j:ℝ)*lower j y)*((j:ℝ)*loss j t) ≤ 56) :
    20 < (j:ℝ)*lower j y := by
  by_contra! hl
  exact hh.not_gt (remote_product_lower hy hy' ht he hp hj ho ha hl
    (by norm_num : 2003/1000*(20:ℝ) ≤ 401/10) remote_exp_twenty le_rfl (by norm_num))

end Patterns.Weighted.AxisFlow
