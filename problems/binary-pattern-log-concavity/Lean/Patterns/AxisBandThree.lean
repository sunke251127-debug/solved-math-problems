import Patterns.AxisBandGain
import Patterns.AxisBandScores

/-!
# Remove all three-bit patterns at the first cutoff

The comparison is strict at all finite supported centers,
including zero weight and scores one through three. The
reference in the remaining tests still uses P = K = 1.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis LocalAxis

variable {c : Center} {s : Side} {z : ℝ}

theorem first_cap (hz : 0 ≤ z) : z ∈ cap 1 1 := by
  rw [cap_unbounded (P:=1) (K:=1) le_rfl le_rfl (by decide)]
  exact hz

theorem first_three (hp : c.p = 1) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := by
  have hc : c.fits 1 1 := ⟨c.hp,c.hk⟩
  rcases le_or_gt z 1 with ht|ht
  · exact unit_strict le_rfl le_rfl ⟨hz,ht⟩ c hc hi
  rcases le_or_gt c.k 3 with hk|hk
  · exact ScoreThree.through_three le_rfl le_rfl (first_cap hz) hc hk hi
  exact three_large hp hk ht.le

theorem Point.first (h : Point 1 1 s z c) : 2 ≤ c.p := by
  have hp : 1 ≤ c.p := c.hp
  have hc := h.2.2.1
  exact lt_of_le_of_ne hp fun he => (first_three he.symm h.1.1 hc.2.1).not_ge hc.2.2.le

theorem first_iff (hz : 0 ≤ z) :
    z ∈ valid 1 1 ↔ ∀ c : Center, 2 ≤ c.p → 4 ≤ c.k → c.three →
      2*c.k+c.p ≤ c.n+4 → reference 1 1 z ≤ c.gap z := by
  rw [valid_iff le_rfl le_rfl hz]
  constructor
  · exact fun h c hp _ ht _ => h c ⟨c.hp,c.hk⟩ ((c.three_iff hz hp).mp ht).2.1
  intro h c hc hi
  by_contra! he
  have hp : 2 ≤ c.p := lt_of_le_of_ne hc.1
    (fun e => (first_three e.symm hz hi).not_ge he.le)
  have hk := ScoreThree.four_le le_rfl le_rfl (first_cap hz) hc hi he.le
  have ht := (c.three_iff hz hp).mpr (supported hz hi he.le)
  exact he.not_ge (h c hp hk ht (FiniteAxis.triangle le_rfl le_rfl hz hc hi he.le hp))

end Patterns.Weighted.AxisBand
