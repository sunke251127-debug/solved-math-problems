import Patterns.AxisFlowEdgeSpread

/-!
# Comparing speed and spread in the narrow regime

If the spread is small, the geometric mean is small
as well. At widths at least three the remaining cost
is at least 2/5. A small spread forces the share past
4/5 and allows the excess speed to be paid for twice.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem spread_split (hp : 1 ≤ p) (hx : 0 < x) (hu : x < 1)
    (he : 0 ≤ e) :
    Density.geom x+e*(1-e^2)*saddleLoss p x^2 ≤ Density.spread p x e := by
  have hg := Density.geom_pos hx hu
  rw [saddle_spread,fixedSpread]
  linarith only [sq_nonneg (Density.geom x),mul_nonneg he (Density.variance_nonneg hp hx hu)]

theorem narrow_scalar (hg : 0 ≤ g) (hd : 2/5 ≤ d) (he : 1/2200 ≤ e) (hf : e ≤ 1)
    (hv : g+e*(1-e^2)*d^2 ≤ 1/50000) :
    (1-e)*d ≤ 2*(e*(1-e^2)*d^2) := by
  have hh : 4/5 ≤ e := by
    by_contra! hh
    have hl : (4/5:ℝ)^2 ≥ e^2 :=
      pow_le_pow_left₀ (by linarith only [he]) hh.le 2
    have hu : (9:ℝ)/25 ≤ 1-e^2 := by linarith only [hl]
    have hq : 0 ≤ e := by linarith only [he]
    have hw := mul_le_mul (mul_le_mul he hu (by norm_num) hq)
      (pow_le_pow_left₀ (by norm_num) hd 2) (by norm_num)
      (mul_nonneg hq (by linarith only [hu]))
    linarith only [hw,hg,hv]
  have hp : 0 ≤ d := by linarith only [hd]
  have hq : 0 ≤ e := by linarith only [hh]
  have hl : 9/5 ≤ 1+e := by linarith only [hh]
  have ha := mul_le_mul (mul_le_mul hh hl (by norm_num) hq) hd (by norm_num)
    (mul_nonneg hq (by positivity))
  have hs : 1 ≤ 2*(e*(1+e)*d) := by linarith only [ha]
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg (sub_nonneg.mpr hf) hp)]

end Patterns.Weighted.AxisFlow
