import Patterns.AxisFlowFibreWords
import Patterns.AxisFlowPivotSecond

/-!
# Eliminating actual width two at the second starting width

At minimum score one, the limiting line has slope
minus one third. The comparison holds at every positive
center of actual width two, for all nonnegative weights.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {c : Center} {P K k i n : ℕ} {z : ℝ}

theorem second_two (hp : c.p=2) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := by
  have hc : c.fits 2 1 := ⟨hp.ge,c.hk⟩
  rcases le_or_gt z 1 with hu|hu
  · exact unit_strict (by decide) le_rfl ⟨hz,hu⟩ c hc hi
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one (by decide) hc hk hz hi
  rw [reference_one (P:=2) (by decide) hz]
  have ht := Fibre.literal_gain hp hk hu.le hi
  norm_num [scale,Ray.rate]
  linarith only [ht]

theorem second_three_up_iff (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, 3 ≤ c.p → c.p ≤ 40 → 4 ≤ c.k → (26 ≤ c.p → c.k ≤ 15) →
      0 < c.row z c.k → reference 2 1 z ≤ c.gap z := by
  rw [second_widths_iff hz]
  constructor
  · exact fun h c hp => h c (by omega)
  intro h c hp hw hk hu hi
  rcases eq_or_lt_of_le hp with he|hp
  · exact (second_two he.symm hz hi).le
  exact h c hp hw hk hu hi

end Patterns.Weighted.AxisFlow
