import Patterns.AxisFlowRowWideWords
import Patterns.AxisFlowRowFourAssembly
import Patterns.AxisFlowRowThreeSecond
import Patterns.AxisFlowBiFour

/-!
# Width four at the second cutoff

The grouped comparison reaches weight sixteen fifths.
Beyond this point the separated minor is strictly
stronger than the reference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {c : Center} {z : ℝ}

theorem second_four (hp : c.p=4) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := by
  have hc : c.fits 2 1 := ⟨by omega,c.hk⟩
  rcases le_or_gt z 1 with hu|hu
  · exact unit_strict (by decide) le_rfl ⟨hz,hu⟩ c hc hi
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one (by decide) hc hk hz hi
  rw [reference_one (P:=2) (by decide) hz]
  norm_num [scale,Ray.rate]
  rcases le_or_gt z (16/5) with hw|hw
  · have ht : RowNewton.Certified c.p z := hp.symm ▸ RowNewton.four_certified hz hw
    linarith only [WideRow.literal_gain ht (by omega) hk hu.le hi]
  have hg := apart_floor (by omega) hk hz (apart_at_four hp hz) hi
  linarith only [hg,hw]

theorem second_five_up_iff (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 40 → 4 ≤ c.k → (26 ≤ c.p → c.k ≤ 15) →
      0 < c.row z c.k → reference 2 1 z ≤ c.gap z := by
  rw [second_four_up_iff hz]
  constructor
  · exact fun h c hp => h c (by omega)
  intro h c hp hw hk hu hi
  rcases eq_or_lt_of_le hp with he|hp
  · exact (second_four he.symm hz hi).le
  exact h c hp hw hk hu hi

end Patterns.Weighted.AxisFlow
