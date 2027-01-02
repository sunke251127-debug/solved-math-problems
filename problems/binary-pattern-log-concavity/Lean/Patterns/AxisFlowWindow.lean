import Patterns.AxisFlowOddIndex
import Patterns.AxisFlowRemaining

/-!
# A finite length window away from the first odd column

The original reference is bounded by the first retained
odd limit at every allowed width. Together with the
slope comparison this gives an integer upper bound
on the available length whenever the slot count is larger.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {P K k r s i j p n : ℕ} {c : Center} {x z e : ℝ}

theorem long_index (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 4 ≤ c.p) (hl : LongWord c) (ho : slotsAt c%2=1) (hz : 0 ≤ z)
    (hw : 4*orderAt c*(slotsAt c+2) ≤ (slotsAt c-firstOddAtLeast K)*usable c) :
    reference P K z < c.gap z := by
  have hk := c.hk
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hd : orderAt c ≤ slotsAt c+1 := by omega
  have hn : 0 < usable c := room_pos c.hp (by omega : 1 ≤ slotsAt c+1)
    (reserve_long (i:=slotsAt c) (p:=c.p) (n:=usable c) hl)
  have hh := keep_width (by omega : 1 < c.p) hn (r:=slotsAt c) hl hd
  have hu : 0 < keep (usable c) (orderAt c) := by
    by_contra! h
    have hx := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) c.p) h
    have hq := hh.trans hx
    norm_num at hq
  have he := common_shifted (c.atWeight z hz).model hp ho (n:=usable c) hl hd hu
  have hj := firstOddAtLeast_odd K
  have hm := firstOddAtLeast_le_of_odd (hc.2.trans hr) ho
  have hx := div_nonneg hz (sq_nonneg (c.p:ℝ))
  have hw' := pay_index hj ho hm hx hn hu hw
  rw [← div_mul_eq_div_div,← mul_pow] at hw'
  apply lt_of_le_of_lt ((FiniteAxis.le_odd hP hK hz hc.1 (le_firstOddAtLeast K) hj).trans hw')
  exact (target_odd (div_nonneg hz (by positivity)) hr hs ht).trans_lt
    (word_diagonal c hz hp hl he)

theorem index_window (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 4 ≤ c.p) (hl : LongWord c) (ho : slotsAt c%2=1) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference P K z) :
    (slotsAt c-firstOddAtLeast K)*usable c < 4*orderAt c*(slotsAt c+2) ∧
    (slotsAt c=firstOddAtLeast K ∨ usable c < 2*orderAt c*(slotsAt c+2)) := by
  have hh := firstOddAtLeast_le_of_odd (hc.2.trans (slot_range c).1) ho
  have ht := firstOddAtLeast_odd K
  have hu := lt_of_not_ge fun hw => hg.not_gt (long_index hP hK hc hp hl ho hz hw)
  refine ⟨hu,or_iff_not_imp_left.mpr fun he => ?_⟩
  have hn := Nat.mul_le_mul_right (usable c) (by omega : 2 ≤ slotsAt c-firstOddAtLeast K)
  rw [show 4*orderAt c*(slotsAt c+2) = 2*(2*orderAt c*(slotsAt c+2)) by ring] at hu
  omega

end Patterns.Weighted.AxisFlow
