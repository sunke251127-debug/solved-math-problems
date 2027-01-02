import Patterns.AxisFlowRadialActivity

/-!
# A lower bound on the width before the switch

The activity test for the first type of contact has
z/p² < 506. With two sites reserved, the exponential
estimate bounds the inverse width by 200/11.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem radial_front_exp (hy : 200/11 ≤ y) : 81/20*y ≤ Real.exp (6/25*y) := by
  have hh : 74 ≤ Real.exp (109/25) := by
    have he : 2718/1000 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hf : 34/25 ≤ Real.exp (9/25) := by linarith only [Real.add_one_le_exp (9/25)]
    have hg := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 4) hf (by norm_num)
      (pow_pos (Real.exp_pos _) _).le
    rw [← Real.exp_nat_mul,← Real.exp_add,show ((4:ℕ):ℝ)*1+9/25=109/25 by norm_num] at hg
    linarith only [hg]
  have ht := mul_le_mul hh (Real.add_one_le_exp (6/25*y-109/25))
    (by linarith only [hy]) (Real.exp_pos _).le
  rw [← Real.exp_add,show (109:ℝ)/25+(6/25*y-109/25)=6/25*y by ring] at ht
  linarith only [ht,hy]

theorem radial_front_power (hp : 55 ≤ p) (hx : 0 < x) (hu : x < 1)
    (ha : width p x ≤ 11/200) : 268*x^(p-2) ≤ width p x^4 := by
  have hn : 0 < p := by omega
  let y := (p:ℝ)*(1-x)
  have ht : 0 < y := mul_pos (by positivity) (sub_pos.mpr hu)
  have hw : width p x*y=1 := radial_reciprocal (by omega) hu
  have hy : 200/11 ≤ y := by linarith only [hw,mul_le_mul_of_nonneg_right ha ht.le]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 81/20*y) (radial_front_exp hy) 4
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
