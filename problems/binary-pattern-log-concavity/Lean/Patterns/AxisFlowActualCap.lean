import Patterns.AxisFlowProfileRise
import Patterns.AxisFlowSeparateIndex

/-!
# Using the first correction at the actual slot count

If the slot count exceeds the first retained odd
index then the latter is already in the region of
monotonicity. No other score comparison is required.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {P K p r s j n i : ℕ} {c : Center} {u v x y a b z : ℝ}

theorem actual_cap (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hl : LongWord c)
    (hz : 0 ≤ z) (hg : c.gap z ≤ reference P K z)
    (ht : 0 ≤ firstCoeff P (firstOddAtLeast K) z) :
    firstCoeff P (firstOddAtLeast K) z ≤ firstCoeff c.p (slotsAt c) z := by
  have hh := sharp_index hP hK hc hp hk hl hz hg
  obtain ⟨he,ho,_⟩ := long_contact hP hK hc hp hk hz hg hl
  have hj := firstOddAtLeast_odd K
  have hm := firstOddAtLeast_le_of_odd (hc.2.trans (slot_range c).1) ho
  rcases (split_index hp hj ho hm hh).1 with hv|hv
  · rw [he,hv]
  rw [he]
  exact coeff_rise hP hz (by omega) (by omega) ht hm

end Patterns.Weighted.AxisFlow
