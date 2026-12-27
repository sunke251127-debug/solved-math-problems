import Patterns.AxisFlowThinTrial

/-!
# Comparing powers at nearby odd and slot indices

The odd column requires at most three extra
powers. Bernoulli's inequality supplies a fixed
margin after paying for these powers.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_cube (he : 0 < e) (hu : e ≤ 1/100) :
    (1+14/10*e)^3 ≤ 1+5*e := by
  have hh := mul_le_mul_of_nonneg_right hu he.le
  linarith only [hh,he,mul_le_mul_of_nonneg_right hu (sq_nonneg e)]

theorem thin_margin_power (hr : 1000 ≤ r) (he : 0 < e) (hu : e ≤ 1/100)
    (hl : 8/100 ≤ (r:ℝ)*e) :
    102/100*(1+14/10*e)^3 ≤ (1+48/100*e)^(r-1) := by
  have ht : (1000:ℝ) ≤ r := by exact_mod_cast hr
  have hb := one_add_mul_le_pow (show -2 ≤ 48/100*e by linarith only [he]) (r-1)
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at hb
  linarith only [hb,hl,thin_cube he hu,mul_le_mul_of_nonneg_right ht he.le]

theorem thin_dominates (hr : 1000 ≤ r) (hj : j ≤ r+1)
    (he : 0 < e) (hu : e ≤ 1/100) (hl : 8/100 ≤ (r:ℝ)*e) :
    102/100*thinPower r e ≤ (1/(1+14/10*e))^(j+1) := by
  have hm : (1+48/100*e)*(1+14/10*e) ≤ 1+19/10*e := by
    linarith only [mul_le_mul_of_nonneg_right hu he.le,he]
  have ht : (1+14/10*e)^(j+1) ≤ (1+14/10*e)^(r-1+3) :=
    pow_le_pow_right₀ (by linarith only [he]) (by omega)
  rw [pow_add _ (r-1) 3,mul_comm ((1+14/10*e)^(r-1))] at ht
  have hw := mul_le_mul_of_nonneg_right (thin_margin_power hr he hu hl)
    (show 0 ≤ (1+14/10*e)^(r-1) by positivity)
  rw [← mul_pow] at hw
  rw [thinPower,thinRatio,div_pow,div_pow,one_pow,one_pow,← mul_div_assoc,
    mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  rw [← mul_assoc]
  exact hw.trans (pow_le_pow_left₀ (by positivity) hm _)

end Patterns.Weighted.AxisFlow
