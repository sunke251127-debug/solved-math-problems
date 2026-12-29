import Patterns.AxisFlowRadialWidth

/-!
# An exponential bound with one unfixed site

A missing site costs less than two percent in the exponent.
Using a tangent to the exponential at 27/5 leaves a factor
18 in the linear estimate and 324 after squaring.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem radial_exponential (hy : 100/9 ≤ y) : 18*y ≤ Real.exp (49/100*y) := by
  have hh : 200 ≤ Real.exp (27/5) := by
    have he : 27/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hf : 7/5 ≤ Real.exp (2/5) := by linarith only [Real.add_one_le_exp (2/5)]
    have hg := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 5) hf (by norm_num)
      (pow_pos (Real.exp_pos _) _).le
    rw [← Real.exp_nat_mul,← Real.exp_add,show ((5:ℕ):ℝ)*1+2/5=27/5 by norm_num] at hg
    linarith only [hg]
  have ht := mul_le_mul hh (Real.add_one_le_exp (49/100*y-27/5))
    (by linarith only [hy]) (Real.exp_pos _).le
  rw [← Real.exp_add,show (27:ℝ)/5+(49/100*y-27/5)=49/100*y by ring] at ht
  linarith only [ht,hy]

theorem radial_exponent (hp : 55 ≤ p) (hu : x < 1) :
    49/50*((p:ℝ)*(1-x)) ≤ (↑(p-1):ℝ)*(1-x) := by
  have hh : (55:ℝ) ≤ p := by exact_mod_cast hp
  rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (sub_pos.mpr hu).le

theorem radial_power (hp : 55 ≤ p) (hx : 0 < x) (hu : x < 1)
    (hy : 100/9 ≤ (p:ℝ)*(1-x)) :
    324*((p:ℝ)*(1-x))^2*x^p ≤ x := by
  let y := (p:ℝ)*(1-x)
  have hny : 0 < y := by unfold y; linarith only [hy]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 18*y) (radial_exponential (y:=y) hy) 2
  rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(49/100*y)=49/50*y by norm_num <;> ring] at hh
  have ht : x ≤ Real.exp (-(1-x)) := by linarith only [Real.add_one_le_exp (-(1-x))]
  have he := pow_le_pow_left₀ hx.le ht (p-1)
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at he
  have hb := hh.trans (Real.exp_le_exp.mpr (radial_exponent hp hu))
  have hc := (mul_le_mul_of_nonneg_left hb (pow_pos hx (p-1)).le).trans he
  have hl := mul_le_mul_of_nonneg_right hc hx.le
  change 324*y^2*x^p ≤ x
  rw [show x^p=x^(p-1)*x by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]]
  linarith only [hl]

end Patterns.Weighted.AxisFlow
