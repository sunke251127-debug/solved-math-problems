import Patterns.AxisFlowCircleAmp

/-!
# A direct bound for the centered difference

The left and right contributions have already
been combined. Their square vanishes to second
order at the unit step.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem circle_change (hr : 0 ≤ R) (hb : 0 ≤ b) (ht : b ≤ 2) (hy : ‖Y‖ ≤ 1) :
    ‖pulseChange R b Y‖ ≤ R*‖Y-1‖^2+2 := by
  unfold pulseChange
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_neg,norm_pow,norm_mul,Complex.norm_of_nonneg hr,Complex.norm_of_nonneg hb]
  exact add_le_add le_rfl ((mul_le_of_le_one_right hb hy).trans ht)

theorem circle_rough (hr : 1 ≤ R) (hb : 0 ≤ b) (ht : b ≤ 2) (hy : ‖Y‖ ≤ 1) :
    ‖pulseChange R b Y‖ ≤ 6*R := by
  have hl := zero_le_one.trans hr
  have hh := norm_sub_le Y 1
  rw [norm_one] at hh
  have hm := pow_le_pow_left₀ (norm_nonneg _) (show ‖Y-1‖ ≤ 2 by linarith only [hy,hh]) 2
  linarith only [circle_change hl hb ht hy,hr,mul_le_mul_of_nonneg_left hm hl]

theorem circle_displacement (A : ℂ) (t : ℝ) :
    ‖A*phaseUnit t-1‖^2 ≤ 2*‖A-1‖^2+2*t^2 := by
  have hh := norm_add_le ((A-1)*phaseUnit t) (phaseUnit t-1)
  rw [show (A-1)*phaseUnit t+(phaseUnit t-1)=A*phaseUnit t-1 by ring,norm_mul,
    phase_norm_one,mul_one] at hh
  have hd := hh.trans (add_le_add le_rfl (phase_unit_le t))
  have hm := pow_le_pow_left₀ (norm_nonneg _) hd 2
  linarith only [hm,sq_nonneg (‖A-1‖-|t|),sq_abs t]

theorem circle_center (hr : 0 < R) (hh : 1 ≤ H) (hb : 0 ≤ b) (ht : b ≤ 2)
    (ha : ‖A‖ ≤ 1) (hd : ‖A-1‖ ≤ 1) (hl : R*‖A-1‖ ≤ u^2)
    (he : R*t^2=H*u^2) :
    ‖pulseChange R b (A*phaseUnit t)‖ ≤ H*(4*u^2+2) := by
  have hy : ‖A*phaseUnit t‖ ≤ 1 := by rwa [norm_mul,phase_norm_one,mul_one]
  have hm := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg (A-1)) hd) hr.le
  linarith only [circle_change hr.le hb ht hy,hm,hl,hh,he,
    mul_le_mul_of_nonneg_left (circle_displacement A t) hr.le,
    mul_le_mul_of_nonneg_right hh (sq_nonneg u)]

end Patterns.Weighted.AxisFlow
