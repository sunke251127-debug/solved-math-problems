import Patterns.AxisBandThree
import Patterns.AxisFlowShort

/-!
# Removing every pattern of at most five bits at the first cutoff

The lower bound with slope −2/3 is used only above one,
where it is strictly greater than the reference. The unit
interval and the three low scores have separate proofs.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis LocalAxis

variable {c : Center} {s : Side} {z : ℝ}

theorem first_short (hp : c.p ≤ 3) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := by
  have hc : c.fits 1 1 := ⟨c.hp,c.hk⟩
  rcases eq_or_ne c.p 1 with he|he
  · exact first_three he hz hi
  rcases le_or_gt z 1 with hs|hs
  · exact unit_strict le_rfl le_rfl ⟨hz,hs⟩ c hc hi
  rcases le_or_gt c.k 3 with hk|hk
  · exact ScoreThree.through_three le_rfl le_rfl (first_cap hz) hc hk hi
  have hh : 1 ≤ c.p := c.hp
  exact AxisFlow.short_large (by omega) hk hs

theorem Point.six (h : Point 1 1 s z c) : 4 ≤ c.p := by
  have hc := h.2.2.1
  by_contra! hh
  exact (first_short (by omega) h.1.1 hc.2.1).not_ge hc.2.2.le

theorem six_iff (hz : 0 ≤ z) :
    z ∈ valid 1 1 ↔ ∀ c : Center, 4 ≤ c.p → 4 ≤ c.k → c.three →
      2*c.k+c.p ≤ c.n+4 → reference 1 1 z ≤ c.gap z := by
  rw [first_iff hz]
  constructor
  · exact fun h c hp => h c (by omega)
  intro h c hp hk ht hn
  rcases le_or_gt c.p 3 with he|he
  · exact (first_short he hz ((c.three_iff hz hp).mp ht).2.1).le
  exact h c he hk ht hn

end Patterns.Weighted.AxisBand
