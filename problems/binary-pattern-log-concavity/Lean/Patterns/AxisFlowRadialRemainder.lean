import Patterns.AxisFlowRadialStationary

/-!
# The nonnegative remainder of the quadratic coefficient

The two terms have separate controls. In the first we
drop the linear correction to the tail. In the second
we retain the mixture variance before estimating the
truncated variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

def radialRemainder (a b q d e : ℝ) :=
  (a-b/2)*radialFixed a b q e/d-radialQuadratic a b q d e

theorem radial_remainder (hd : 0 < d) (a b q e : ℝ) :
    2*d^2*radialRemainder a b q d e =
      d*e*(q*(1+q))*(1+2*q-(2*a-b))+
      2*(radialMix e*d^2)*radialTile a b q := by
  unfold radialRemainder radialFixed radialQuadratic radialThird radialTile
  field_simp <;> ring

theorem RadialData.rem_nn (h : RadialData a b q d e) :
    0 ≤ radialRemainder a b q d e := by
  have ha : 0 ≤ 1+2*q-(2*a-b) := by linarith only [h.narrow,h.tail,h.step]
  have hd := h.pos
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*d^2 by positivity)
  rw [radial_remainder hd]
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_pos hd h.share).le
    (mul_nonneg h.tail (add_nonneg zero_le_one h.tail))) ha)
    (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg h.mix_nn (sq_nonneg d))) h.tile)

theorem RadialData.rem_tail (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b) :
    d*e*(q*(1+q))*(1+2*q-(2*a-b)) ≤ radialVar a b q d e/600 := by
  have ht := mul_nonneg h.tail (add_nonneg zero_le_one h.tail)
  have he : d*e ≤ 1/2 := (mul_le_of_le_one_right h.pos.le h.lt.le).trans h.half
  have hg := mul_nonneg ht (show 0 ≤ 1+2*q by linarith only [h.tail])
  linarith only [h.third hq,h.free_var,mul_le_mul_of_nonneg_right he hg,
    mul_nonneg (mul_nonneg (mul_pos h.pos h.share).le ht)
      (show 0 ≤ 2*a-b by linarith only [h.free,h.step])]

end Patterns.Weighted.AxisFlow
