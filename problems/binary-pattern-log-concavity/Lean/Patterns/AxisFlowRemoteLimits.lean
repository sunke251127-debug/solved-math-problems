import Patterns.AxisFlowRemoteExponent

/-!
# Two numerical bounds for the exponential

The estimate at 42.1 uses one rational upper bound
for exp(1) and the tangent bound for exp(-0.1).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem remote_exp_small : Real.exp 31 ≤ 10^15 := by
  have he : Real.exp 1 ≤ 272/100 := by linarith only [Real.exp_one_lt_d9]
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he 31
  rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at hh
  linarith only [hh]

theorem remote_exp_large : Real.exp (421/10) ≤ 2*10^18 := by
  have he : Real.exp 1 ≤ 272/100 := by linarith only [Real.exp_one_lt_d9]
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he 42
  rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at hh
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1/10))
    (Real.exp_pos (421/10)).le
  rw [← Real.exp_add,show (-1:ℝ)/10+421/10=42 by norm_num] at hl
  linarith only [hh,hl]

theorem remote_product_lower (hy : y ∈ Icc (0:ℝ) 1) (hy' : y ≤ 1/10^12)
    (ht : 0 < t) (he : 1-y=4*t*y) (hp : P ≤ 54)
    (hj : 1000000000000000000 ≤ j) (ho : j%2=1) (ha : 0 ≤ profile P j y)
    (hl : (j:ℝ)*lower j y ≤ r) (hr : 2003/1000*r ≤ a) (hb : Real.exp a ≤ b)
    (hf : f ≤ 56) (hs : f*b ≤ 59*10^18) :
    f < (1-y)*((j:ℝ)*lower j y)*((j:ℝ)*loss j t) := by
  have hn : (1000000000000000000:ℝ) ≤ j := by exact_mod_cast hj
  have hx := remote_exponent hy hy' ht he hp hj ha
  have hv : 99/100 ≤ 1-y := by linarith only [hy']
  have hq : 0 ≤ (j:ℝ)*loss j t := by unfold loss; positivity
  rcases le_or_gt ((j:ℝ)*lower j y) 15 with hu|hu
  · have hw := remote_exponential ht ho (by linarith only [hx,hu] :
      ((j:ℝ)+1)/Real.sqrt t ≤ 31) remote_exp_small
    have hg := profile_floor hy (by omega : 50 ≤ j) (by omega : 10*(P+2) ≤ j) ha
    have hd := mul_le_mul hv hg (by norm_num) (by linarith only [hv])
    linarith only [mul_le_mul_of_nonneg_right hd hq,hw,hn,hf]
  have hw := remote_exponential ht ho (by linarith only [hx,hl,hr] :
    ((j:ℝ)+1)/Real.sqrt t ≤ a) hb
  have hd := mul_le_mul hv hu.le (by norm_num) (by linarith only [hv])
  apply lt_of_mul_lt_mul_right _ ((Real.exp_pos a).trans_le hb).le
  linarith only [hs,mul_le_mul_of_nonneg_right hd (mul_nonneg hq ((Real.exp_pos a).trans_le hb).le),
    hw,hn]

end Patterns.Weighted.AxisFlow
