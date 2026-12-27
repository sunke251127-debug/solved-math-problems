import Patterns.AxisFlowWindow

/-!
# An activity-independent slot bound for long contacts

The window length and the lower bound for a long word
combine to give a cap with integer coefficients. Only
one slot count can remain if the width is sufficiently
large compared with the reference score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {P K k r s i j p n : ℕ} {c : Center} {x z e : ℝ}

theorem index_cap (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 4 ≤ c.p) (hl : LongWord c) (ho : slotsAt c%2=1) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference P K z) :
    3*c.p*(slotsAt c-firstOddAtLeast K) < 4*(slotsAt c+2) := by
  have hw := (index_window hP hK hc hp hl ho hz hg).1
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hk := c.hk
  have hh : 3*orderAt c*c.p ≤ usable c :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 3*orderAt c ≤ 3*slotsAt c+4)) hl
  have hx := (Nat.mul_le_mul_left (slotsAt c-firstOddAtLeast K) hh).trans_lt hw
  by_contra! hn
  have he := Nat.mul_le_mul_left (orderAt c) hn
  exact (not_le_of_gt hx) (by convert he using 1 <;> ring)

theorem only_first (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 4 ≤ c.p) (hl : LongWord c) (ho : slotsAt c%2=1) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference P K z)
    (hw : 2*(firstOddAtLeast K+4) ≤ 3*c.p) : slotsAt c=firstOddAtLeast K := by
  have hh := firstOddAtLeast_le_of_odd (hc.2.trans (slot_range c).1) ho
  have ht := firstOddAtLeast_odd K
  by_contra he
  have hd : 2 ≤ slotsAt c-firstOddAtLeast K := by omega
  have hx := index_cap hP hK hc hp hl ho hz hg
  have hb := Nat.mul_le_mul_right (slotsAt c-firstOddAtLeast K) hw
  have hv := Nat.mul_le_mul_left (2*firstOddAtLeast K+4) hd
  rw [show 2*(firstOddAtLeast K+4) = (2*firstOddAtLeast K+4)+4 by omega,Nat.add_mul] at hb
  omega

end Patterns.Weighted.AxisFlow
