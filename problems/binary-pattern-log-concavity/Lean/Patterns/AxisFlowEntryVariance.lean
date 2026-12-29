import Patterns.AxisFlowEntryShare

/-!
# Endpoint estimates at width 55

The tail correction to the geometric variance is
below one four-hundredth over the entire trial range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem entry_geom (hx : 0 < x) (ht : x ≤ 24/31) :
    Density.geom x ≤ 24/7 ∧ Density.geom (x^55) ≤ 1/1250000 := by
  have hu : x < 1 := by linarith only [ht]
  constructor
  · rw [Density.geom,div_le_iff₀ (sub_pos.mpr hu)]
    linarith only [ht]
  have hw : x^55 ≤ 1/1250001 :=
    (pow_le_pow_left₀ hx.le ht 55).trans (by norm_num)
  rw [Density.geom,div_le_iff₀ (by linarith only [hw])]
  linarith only [hw]

theorem entry_variance (hx : 0 < x) (ht : x ≤ 24/31) :
    Density.geom x*(1+Density.geom x)-1/400 ≤ Density.variance 55 x := by
  have hu : x < 1 := by linarith only [ht]
  have hn := Density.geom_pos (pow_pos hx 55) (pow_lt_one₀ hx.le hu (by decide))
  have hh := (entry_geom hx ht).2
  rw [Density.variance,Nat.cast_ofNat]
  linarith only [hh,pow_le_pow_left₀ hn.le hh 2]

end Patterns.Weighted.AxisFlow
