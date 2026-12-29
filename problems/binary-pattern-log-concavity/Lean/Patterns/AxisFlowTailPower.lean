import Patterns.AxisFlowTailWindow
import Patterns.BulkMargin

/-!
# A wider activity range for the radius estimate

For inverse width at least twenty the truncated
geometric power would force the scaled activity
above 2000. Two positions are reserved in the
exponent to preserve the exact share identity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_front_exp (hy : 20 ≤ y) : 6*y ≤ Real.exp (6/25*y) := by
  have hh : 120 ≤ Real.exp (24/5) := by
    have he : 2718/1000 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hf : 122/100 ≤ Real.exp (1/5) := by
      linarith only [Density.Barrier.exp_two_terms (by norm_num : (0:ℝ) ≤ 1/5)]
    have hg := mul_le_mul he hf (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hg
    have hu := pow_le_pow_left₀ (by norm_num) hg 4
    rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(1+1/5)=24/5 by norm_num] at hu
    linarith only [hu]
  have ht := mul_le_mul hh (Real.add_one_le_exp (6/25*y-24/5))
    (by linarith only [hy]) (Real.exp_pos _).le
  rw [← Real.exp_add,show (24:ℝ)/5+(6/25*y-24/5)=6/25*y by ring] at ht
  linarith only [ht,hy]

theorem tail_front_power (hp : 55 ≤ p) (hx : 0 < x) (hu : x < 1)
    (ha : width p x ≤ 1/20) : 1296*x^(p-2) ≤ width p x^4 := by
  have hn : 0 < p := by omega
  let y := (p:ℝ)*(1-x)
  have ht : 0 < y := mul_pos (by positivity) (sub_pos.mpr hu)
  have hw : width p x*y=1 := radial_reciprocal (by omega) hu
  have hy : 20 ≤ y := by linarith only [hw,mul_le_mul_of_nonneg_right ha ht.le]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 6*y) (tail_front_exp hy) 4
  rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(6/25*y)=24/25*y by norm_num <;> ring] at hh
  have hd : 24/25*y ≤ (↑(p-2):ℝ)*(1-x) := by
    have hr : (55:ℝ) ≤ p := by exact_mod_cast hp
    unfold y
    rw [Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) (sub_pos.mpr hu).le
  have he := pow_le_pow_left₀ hx.le
    (show x ≤ Real.exp (-(1-x)) by linarith only [Real.add_one_le_exp (-(1-x))]) (p-2)
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at he
  have hb := hh.trans (Real.exp_le_exp.mpr hd)
  have hc := (mul_le_mul_of_nonneg_left hb (pow_pos hx (p-2)).le).trans he
  have hl := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ width p x^4)
  have hm := congrArg (fun u : ℝ => x^(p-2)*u^4) hw
  linarith only [hl,hm,pow_pos hx (p-2)]

end Patterns.Weighted.AxisFlow
