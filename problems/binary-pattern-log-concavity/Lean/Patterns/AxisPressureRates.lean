import Patterns.AxisPressureRadial

/-!
# Exponential estimates for the last unbounded range

Only two numerical upper bounds are needed, at 8 and
at 9.7. For the latter, lower bound exp(0.3) by 1.3 and
upper bound exp(10) by 2.72 to the tenth power.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Real Switch AxisBand Density.Barrier

variable {j : ℕ} {t b r : ℝ}

theorem eight_limit : exp 8 ≤ 3300 := by
  have he : exp 1 ≤ 272/100 := by linarith only [exp_one_lt_d9]
  have hh := pow_le_pow_left₀ (exp_pos _).le he 8
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

theorem last_limit : exp (97/10) ≤ 17100 := by
  have he : exp 1 ≤ 272/100 := by linarith only [exp_one_lt_d9]
  have hh := pow_le_pow_left₀ (exp_pos _).le he 10
  rw [← exp_nat_mul] at hh
  norm_num at hh
  have hl := mul_le_mul_of_nonneg_right (add_one_le_exp (3/10)) (exp_pos (97/10)).le
  rw [← exp_add,show (3:ℝ)/10+97/10=10 by norm_num] at hl
  linarith only [hh,hl]

theorem score_improve (ht : 0 < t) (ho : j%2=1)
    (hd : scale 1 j * ((j:ℝ)+1) * response (j/2) t ≤ 1/4)
    (hr : 0 < r) (hm : r * loss j t ≤ response (j/2) t)
    (hb : exp b < 16 * scale 1 j * ((j:ℝ)+1) * r) :
    b < ((j:ℝ)+1)/√t := by
  have hs : 0 < scale 1 j * ((j:ℝ)+1) := by unfold scale; positivity
  have he := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (odd_loss ht ho) hr.le) hs.le).trans
      ((mul_le_mul_of_nonneg_left hm hs.le).trans hd)
  rw [exp_neg] at he
  have hw := mul_le_mul_of_nonneg_right he (exp_pos (((j:ℝ)+1)/√t)).le
  rw [mul_assoc (scale 1 j * _),mul_assoc r,mul_assoc (4:ℝ),
    inv_mul_cancel₀ (exp_pos _).ne'] at hw
  apply exp_lt_exp.mp
  linarith only [hb,hw]

end Patterns.Weighted.AxisPressure
