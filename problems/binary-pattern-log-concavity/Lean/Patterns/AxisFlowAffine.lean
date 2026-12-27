import Patterns.AxisFlowSafe
import Patterns.PermanentLine

/-!
# All three rows on the last two lengths before a central hit

Only the lower neighbor can have a hit. At activity zero
the free index T is shifted by two in either direction.
The lower neighbor still has less than p free letters.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Recovery

variable {c : Center} {v : ℕ} {z : ℝ}

def room (c : Center) (v : ℕ) := c.p-4+v

theorem small_score (h : Space.Strip c 0 v) : 2 ≤ c.k := by
  have hh := h.slots
  have hr := (shifts c).1
  omega

theorem affine (h : Space.Strip c 0 v) (hz : 0 ≤ z) :
    c.gap z = c.gap 0 - Space.speed c 1 0 0*z := by
  have hl : Space.atMost c (c.k-1) 1 := h.left.1
  unfold Center.gap Space.speed
  rw [Permanent.linear hl hz,Permanent.fixed h.center.1.bound hz,Permanent.fixed h.right.1 hz,
    Permanent.linear hl le_rfl,Permanent.fixed h.center.1.bound le_rfl,
    Permanent.fixed h.right.1 le_rfl]
  ring

theorem base_left (h : Space.Strip c 0 v) :
    Space.coeff c (c.k-1) 0 = ways (Recovery.total c-2) (room c v+2) := by
  have hk := small_score h
  have hh := h.length
  have hp := h.wide
  have hv := h.side
  have he : c.n = c.k-1+degreeShift c+(c.k-1+rowShift c)+(c.p-2)*0+(room c v+2) := by
    unfold room
    omega
  have ht := Space.edge (by omega : 2 ≤ c.p) (Space.boundary_le c)
    (by omega : 1 ≤ c.k-1+degreeShift c) (by omega : 1 ≤ c.k-1+rowShift c)
    (by omega : 2*0 ≤ c.k-1+rowShift c) (by unfold room; omega : room c v+2 < c.p) he
  rw [← Space.number_cast,bracket_zero (Space.boundary_le c) (by omega),
    show c.k-1+degreeShift c+(c.k-1+rowShift c)=Recovery.total c-2 by
      unfold Recovery.total; omega] at ht
  exact ht

theorem base_middle (h : Space.Strip c 0 v) :
    Space.coeff c c.k 0 = ways (Recovery.total c) (room c v) := by
  have hk := c.hk
  rw [h.center.2,Space.center,Space.countAt,bracket_zero (Space.boundary_le c) (by omega)]
  rfl

theorem base_right (h : Space.Strip c 0 v) :
    Space.coeff c (c.k+1) 0 = ways (Recovery.total c+2) (room c v-2) := by
  rw [h.right.2,Space.right,Space.countAt,bracket_zero (Space.boundary_le c) (by omega),
    show c.k+1+degreeShift c+(c.k+1+rowShift c)=Recovery.total c+2 by
      unfold Recovery.total; omega]
  rfl

end Patterns.Weighted.AxisFlow
