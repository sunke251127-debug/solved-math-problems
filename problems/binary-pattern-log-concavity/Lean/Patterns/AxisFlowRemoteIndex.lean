import Patterns.AxisFlowRemoteTwenty

/-!
# A finite range for the first odd index

The cap bounds the product of the lower iterate
and the odd loss. Each of these factors now has a
lower bound, which gives an upper bound for the
other.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem remote_size_bounds (hy : y ≤ 1/10^12) (ha : 20 < a) (hb : 431/500 < b)
    (hc : (1-y)*a*b ≤ 55001/1000) : a ≤ 64 ∧ b ≤ 3 := by
  have he : 9999/10000 ≤ 1-y := by linarith only [hy]
  have hn : 0 ≤ 1-y := by linarith only [he]
  have hp : 0 ≤ a := by linarith only [ha]
  have hq : 0 ≤ b := by linarith only [hb]
  have hw := mul_le_mul_of_nonneg_right he hp
  constructor
  · linarith only [hc,ha,mul_le_mul hw hb.le (by norm_num) (mul_nonneg hn hp)]
  have hd := mul_le_mul he ha.le (by norm_num) hn
  linarith only [hc,mul_le_mul_of_nonneg_right hd hq]

theorem remote_index (hy : y ∈ Icc (0:ℝ) 1) (hy' : y ≤ 1/10^12)
    (ht : 0 < t) (he : 1-y=4*t*y) (hp : P ≤ 54)
    (hj : 1000000000000000000 ≤ j) (ho : j%2=1) (ha : 0 ≤ profile P j y)
    (hl : (j:ℝ)*lower j y ≤ 64) (hb : (j:ℝ)*loss j t ≤ 3) :
    (j:ℝ) < Real.exp 129 ∧ ((j:ℝ)+1)^2 ≤ 129^2*t := by
  have hn := remote_exponent hy hy' ht he hp hj ha
  have hx : ((j:ℝ)+1)/Real.sqrt t ≤ 129 := by linarith only [hn,hl]
  constructor
  · have hw := remote_exponential ht ho hx (le_refl (Real.exp 129))
    linarith only [hw,mul_le_mul_of_nonneg_right hb (Real.exp_pos 129).le,Real.exp_pos 129]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr ht)] at hx
  have hh := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow,Real.sq_sqrt ht.le] at hh
  exact hh

theorem remote_ceiling (hy : y ∈ Icc (0:ℝ) 1) (ht : 0 < t) (he : 1-y=4*t*y)
    (hl : 20 < (j:ℝ)*lower j y) : 1600*t < (j:ℝ)^2 := by
  have hs : lower j y^2 ≤ y := by
    linarith only [paired hy j,mul_nonneg (lower_mem hy j).1 (width_nonneg hy j)]
  have hu : 400 < (j:ℝ)^2*y := by
    linarith only [mul_pos (sub_pos.mpr hl) (show 0 < (j:ℝ)*lower j y+20 by linarith only [hl]),
      mul_le_mul_of_nonneg_left hs (sq_nonneg (j:ℝ))]
  linarith only [mul_lt_mul_of_pos_left hu ht,
    congrArg (fun a => (j:ℝ)^2*a) he,mul_nonneg (sq_nonneg (j:ℝ)) hy.1]

end Patterns.Weighted.AxisFlow
