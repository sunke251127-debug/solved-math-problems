import Patterns.AxisFlowStairRate
import Patterns.AxisFlowOnlyShort

/-!
# Both signs throughout the remaining short range

The length restriction for the first difference holds
already at score k−1. The same comparison therefore
covers the center and the two neighboring scores.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

theorem Below.step_room (h : Below c) (hp : 24 ≤ c.p) (hk : 12 ≤ c.k)
    (hi : c.k-1 ≤ i) : c.n+1 ≤ (i+degreeShift c-1)*c.p := by
  obtain ⟨hr,hs,hu⟩ := slot_range c
  have he := Nat.mul_le_mul_right c.p
    (show 3*slotsAt c+1 ≤ 4*(i+degreeShift c-1) by omega)
  rw [Nat.add_mul,one_mul,Nat.mul_assoc,Nat.mul_assoc] at he
  have ht : offset c ≤ 1 := Space.boundary_le c
  unfold Below usable at h
  omega

theorem Below.rate_signs (h : Below c) (hp : 24 ≤ c.p) (hk : 12 ≤ c.k)
    (hn : 2 ≤ c.n) (hi : c.k-1 ≤ i) (hz : 0 < z) (hr : 0 < c.row z i) :
    rateChange c (c.n-1) i z ≤ 0 ∧ 0 ≤ rateChange c (c.n+1) i z := by
  have ht := h.step_room hp hk hi
  exact ⟨back_rate hp (by omega) hn (by omega) hz hr,
    ahead_rate hp (by omega) ht hz hr⟩

end Patterns.Weighted.AxisFlow
