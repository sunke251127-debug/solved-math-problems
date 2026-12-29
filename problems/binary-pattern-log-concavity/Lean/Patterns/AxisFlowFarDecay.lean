import Patterns.AxisFlowFarDeviation

/-!
# A common exponential estimate for high weights

Use the estimate with r times the share on the inner
arc and with r x divided by one million outside it.
The polynomial factors in the two bounds differ.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def farDecay (a : ℝ) := Real.exp (-(a/200))

theorem far_log (ha : 100000 ≤ a) : Real.log a ≤ 15+a/100000 := by
  have hp : 0 < a := by linarith only [ha]
  have hv : Real.log 100000 ≤ 15 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith only [Real.exp_one_gt_d9] : (27:ℝ)/10 ≤ Real.exp 1) 15
    rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at hh
    linarith only [hh]
  have hn := Real.log_le_sub_one_of_pos (by positivity : 0 < a/100000)
  rw [Real.log_div hp.ne' (by norm_num)] at hn
  linarith only [hv,hn]

theorem far_exp : Real.exp (-350) ≤ 1/10^140 := by
  have he : Real.exp (-35) ≤ 1/10^14 :=
    (circle_exp 35 (by norm_num : (↑(35:ℕ):ℝ) ≤ 35)).trans (by norm_num)
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he 10
  rw [← Real.exp_nat_mul,show (↑(10:ℕ):ℝ)*(-35)= -350 by norm_num] at hh
  exact hh.trans (by norm_num)

theorem far_decay (ha : 100000 ≤ a) : a^3*farDecay a ≤ 1/10^140 := by
  have hp : 0 < a := by linarith only [ha]
  apply le_trans _ far_exp
  rw [farDecay,← Real.exp_log (by positivity : 0 < a^3),← Real.exp_add,Real.exp_le_exp,
    Real.log_pow,Nat.cast_ofNat]
  linarith only [ha,far_log ha]

theorem far_cost (hr : 0 ≤ R) (he : 1/10^58 ≤ e) (hs : 100000 ≤ R*e) :
    48*R^2*farDecay (R*e) ≤ 1/10^12 := by
  have hp : 0 ≤ farDecay (R*e) := (Real.exp_pos _).le
  have hh : R ≤ 10^58*(R*e) := by linarith only [mul_le_mul_of_nonneg_left he hr]
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hh 2) hp
  have h₂ := mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg (R*e)) hp)
  linarith only [h₁,h₂,far_decay hs]

end Patterns.Weighted.AxisFlow
