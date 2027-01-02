import Patterns.AxisFlowRowThreeWords
import Patterns.AxisFlowFibreSecond

/-!
# Removing width three from the remaining tests

In combination with the first three scores, the length
comparison applies to every finite positive center at
actual width three.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {c : Center} {z : ℝ}

theorem second_three (hp : c.p=3) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := by
  have hc : c.fits 2 1 := ⟨by omega,c.hk⟩
  rcases le_or_gt z 1 with hu|hu
  · exact unit_strict (by decide) le_rfl ⟨hz,hu⟩ c hc hi
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one (by decide) hc hk hz hi
  rw [reference_one (P:=2) (by decide) hz]
  have ht := RowNewton.literal_gain hp hk hu.le hi
  norm_num [scale,Ray.rate]
  linarith only [ht]

theorem second_four_up_iff (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, 4 ≤ c.p → c.p ≤ 40 → 4 ≤ c.k → (26 ≤ c.p → c.k ≤ 15) →
      0 < c.row z c.k → reference 2 1 z ≤ c.gap z := by
  rw [second_three_up_iff hz]
  constructor
  · exact fun h c hp => h c (by omega)
  intro h c hp hw hk hu hi
  rcases eq_or_lt_of_le hp with he|hp
  · exact (second_three he.symm hz hi).le
  exact h c hp hw hk hu hi

end Patterns.Weighted.AxisFlow
