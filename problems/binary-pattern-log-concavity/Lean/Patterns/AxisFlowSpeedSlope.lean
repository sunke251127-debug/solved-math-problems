import Patterns.AxisFlowSpeedFactors
import Patterns.AxisBandSlopes

/-!
# Bounding the weight derivative at a contact

First divide by the positive mass factors, then by
the two positive coefficients. The logarithmic weight
derivative is bounded in terms of the correction terms
and the first score difference in the conditional means.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand LocalAxis

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

def lowerFall (c : Center) (z : ℝ) :=
  multiple c z*((backSquare c z/backFactor c z+bendAt c.k (backTerm c z))/backSpeed c z)

def upperFall (c : Center) (z : ℝ) :=
  multiple c z*((aheadSquare c z/aheadFactor c z-bendAt c.k (aheadTerm c z))/aheadSpeed c z)

theorem slope_range {s : LocalAxis.Side} (h : Point P K s z c)
    (hz : 0 < z) (hp : 2 ≤ c.p) (hk : 132 ≤ c.k) (hn : Below c) :
    lowerFall c z ≤ fall c.gap z ∧ fall c.gap z ≤ upperFall c z := by
  have hm := h.rows.positive
  have ha : 0 < backSpeed c z :=
    lt_of_lt_of_le (by norm_num) (back_speed hn hk h.length hz.le h.rows.2.1)
  have hb : 0 < aheadSpeed c z :=
    lt_of_lt_of_le (by norm_num) (ahead_speed hn hk hz.le h.rows.2.1)
  rw [fall_eq hz h.rows,tilt,lowerFall,upperFall]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hm.le
    rw [div_le_iff₀ ha,← le_sub_iff_add_le,div_le_iff₀ (back_factor_pos h hz (by omega))]
    linarith only [back_bound h hz]
  apply mul_le_mul_of_nonneg_left _ hm.le
  rw [le_div_iff₀ hb,le_sub_iff_add_le,le_div_iff₀ (ahead_factor_pos h hz hp)]
  linarith only [ahead_bound h hz]

end Patterns.Weighted.AxisFlow
