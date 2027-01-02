import Patterns.AxisFlowWordGap

/-!
# Long words at the front of the separated range

For p at least 55 and scores at least 278 the strict
comparison holds at every scaled weight up to 506.
The even slot case also holds at arbitrary weights,
starting already at width 49.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low

variable {P K k r s i j p n : ℕ} {c : Center} {x z e : ℝ}

theorem long_even (hp : 49 ≤ c.p) (hl : LongWord c)
    (he : slotsAt c % 2 = 0) (hz : 0 ≤ z) : scale 1 c.k < c.gap z := by
  have hk := c.hk
  obtain ⟨hr,hs,hu⟩ := slot_range c
  obtain ⟨hb,hb'⟩ := boundary_range c hz
  obtain ⟨hm,hg⟩ := common_even (c.atWeight z hz).model hp (hk.trans hr) he
    (n:=usable c) hl (by omega : orderAt c ≤ slotsAt c+1) hb
  rcases hb' with hb'|hb'
  · have hw := word_diagonal c hz (by omega) hl hm
    rw [hb'] at hw
    exact (target_boundary hk hr).trans_lt hw
  exact (target_flat (by omega : orderAt c ≤ c.k+1)).trans_lt
    (word_diagonal c hz (by omega) hl (hg (.inl hb')))

theorem long_odd (hp : 55 ≤ c.p) (hl : LongWord c) (hk : 278 ≤ c.k)
    (ho : slotsAt c % 2 = 1) (hz : 0 ≤ z) (hu : z/(c.p:ℝ)^2 ≤ 506) :
    oddGap (slotsAt c) (z/(c.p:ℝ)^2) < c.gap z := by
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hh := common_odd (c.atWeight z hz).model hp (by omega : 279 ≤ slotsAt c) ho
    (n:=usable c) hl (by omega : orderAt c ≤ slotsAt c+1) hu
  exact (target_odd (div_nonneg hz (sq_nonneg _)) hr hs ht).trans_lt
    (word_diagonal c hz (by omega) hl hh)

theorem long_strict (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hl : LongWord c)
    (hz : 0 ≤ z) (hu : z/(c.p:ℝ)^2 ≤ 506) : reference P K z < c.gap z := by
  rcases Nat.mod_two_eq_zero_or_one (slotsAt c) with he|ho
  · exact (FiniteAxis.le_flat hc.2 P z).trans_lt (long_even (by omega) hl he hz)
  have hr := hc.2.trans (slot_range c).1
  exact (FiniteAxis.le_odd hP hK hz hc.1 hr ho).trans_lt (long_odd hp hl hk ho hz hu)

end Patterns.Weighted.AxisFlow
