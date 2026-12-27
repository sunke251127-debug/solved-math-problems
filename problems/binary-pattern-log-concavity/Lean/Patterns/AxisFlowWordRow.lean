import Patterns.AxisFlowAllowance
import Patterns.AxisFlowCommonOrder

/-!
# The row formula with the orientation offset removed

Take the actual pair of runs and its orientation.
The offset shortens the available length by zero or one.
All three neighboring scores use the same shortened length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {P K k r s i j p n : ℕ} {c : Center} {x z e : ℝ}

def slotsAt (c : Center) := c.k + rowShift c

def orderAt (c : Center) := c.k + degreeShift c

def usable (c : Center) := c.n - offset c

def LongWord (c : Center) : Prop := (3*slotsAt c+4)*c.p ≤ usable c

theorem slot_range (c : Center) :
    c.k ≤ slotsAt c ∧ c.k ≤ orderAt c ∧ slotsAt c+orderAt c ≤ 2*c.k+1 := by
  unfold slotsAt orderAt rowShift degreeShift
  cases c.base <;> cases c.start <;> simp <;> omega

theorem boundary_range (c : Center) (hz : 0 ≤ z) :
    (c.atWeight z hz).model.boundary ≤ 1 ∧
    (orderAt c = c.k ∨ (c.atWeight z hz).model.boundary = 0) := by
  cases hb : c.base <;> cases hs : c.start <;>
    simp [Center.atWeight,Family.model,orderAt,degreeShift,hb,hs]

theorem word_row (c : Center) (hz : 0 ≤ z) (k : ℕ) :
    c.row z k = row (c.atWeight z hz).model c.p (k+degreeShift c) (usable c)
      (k+rowShift c) 0 := by
  let w := c.atWeight z hz
  have ho : w.offset ≤ c.n := by
    have := c.hn
    unfold Family.offset
    split <;> omega
  change w.words c.n k = row w.model (w.a+w.b) (k+w.model.degreeShift)
    (c.n-w.offset) (k+w.model.rowShift) 0
  rw [w.words_eq_entry _ _ c.hn,entry,row_shift w.model _ _ c.n _ w.offset,if_pos ho]

theorem long_positive (c : Center) (hz : 0 ≤ z) (h : LongWord c) :
    0 < c.row z c.k := by
  obtain ⟨hr,hs,hu⟩ := slot_range c
  have ha : Room c.p (slotsAt c+1) (usable c) (slotsAt c) 0 :=
    (reserve_long (i:=slotsAt c) (p:=c.p) (n:=usable c) h).fewer (by omega)
  rw [word_row c hz]
  exact tier_pos (c.atWeight z hz).model c.hp ha
    (by omega : orderAt c ≤ 2*(slotsAt c+1))

end Patterns.Weighted.AxisFlow
