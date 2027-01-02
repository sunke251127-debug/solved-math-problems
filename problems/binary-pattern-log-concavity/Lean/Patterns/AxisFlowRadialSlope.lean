import Patterns.AxisFlowRadialBand

/-!
# The quadratic coefficient and the predicted slope

The third cumulant of the truncated geometric step
subtracts the tail term q(1+q)(1+2q). The derivative
of the ordinary fraction contributes the final product
in the numerator of the quadratic coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

def radialThird (q : ℝ) := q*(1+q)*(1+2*q)

def radialQuadratic (a b q d e : ℝ) :=
  ((1+e)*(2*a-b)*radialFree a b-e*radialThird q-
    2*radialMix e*d*radialTile a b q)/(2*d)

def radialRatio (a b q d e : ℝ) := radialSpeed a d e^2/radialVar a b q d e

def radialSlope (a b q d e : ℝ) :=
  radialRatio a b q d e*radialFixed a b q e/(d*radialSpeed a d e)-
    radialRatio a b q d e*radialQuadratic a b q d e/radialVar a b q d e

theorem RadialData.mix_nn (h : RadialData a b q d e) : 0 ≤ radialMix e :=
  mul_nonneg h.share.le (sub_nonneg.mpr (pow_le_one₀ h.share.le h.lt.le))

theorem RadialData.fixed_pos (h : RadialData a b q d e) : 0 < radialFixed a b q e :=
  add_pos_of_pos_of_nonneg h.free_pos (mul_nonneg h.share.le h.tile)

theorem RadialData.fixed_le (h : RadialData a b q d e) :
    radialFixed a b q e ≤ 2*radialFree a b := by
  unfold radialFixed
  linarith only [(mul_le_of_le_one_left h.tile h.lt.le).trans h.tile_le]

theorem RadialData.fixed_var (h : RadialData a b q d e) :
    radialFixed a b q e ≤ radialVar a b q d e :=
  le_add_of_nonneg_right (mul_nonneg h.mix_nn (sq_nonneg d))

theorem RadialData.free_var (h : RadialData a b q d e) : radialFree a b ≤ radialVar a b q d e :=
  (le_add_of_nonneg_right (mul_nonneg h.share.le h.tile)).trans h.fixed_var

theorem RadialData.speed_pos (h : RadialData a b q d e) : 0 < radialSpeed a d e := by
  unfold radialSpeed
  linarith only [h.width_pos,h.half,mul_le_of_le_one_left h.pos.le h.lt.le]

theorem RadialData.ratio (h : RadialData a b q d e) :
    0 < radialRatio a b q d e ∧ radialRatio a b q d e < 10073/10000 :=
  ⟨div_pos (sq_pos_of_pos h.speed_pos) h.variance_pos,(div_lt_iff₀ h.variance_pos).mpr h.test⟩

end Patterns.Weighted.AxisFlow
