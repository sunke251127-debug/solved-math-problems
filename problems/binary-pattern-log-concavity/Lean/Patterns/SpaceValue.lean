import Patterns.SpaceStrip
import Patterns.SpaceSlope

/-!
# Three integer leading coefficients from the remaining length

This calculation uses a lower index on the left, a higher one
on the right, and one extra dimer on the left. The left entry
can vanish at the boundary, which is allowed in the limit.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint Filter Topology

variable {c : Center} {k m v S : ℕ}

def number (b s r i d : ℕ) : ℕ :=
  let T := s+(r-2*i)
  (r-i).choose i * (T+d-b).choose T +
    b * (r-1-i).choose i * (T+d-b).choose (T-1)

theorem number_cast (b s r i d : ℕ) :
    (number b s r i d : ℝ) = head b s r i d := by
  simp only [number,head,Nat.cast_add,Nat.cast_mul]

def countAt (c : Center) (k m d : ℕ) :=
  number (boundary c) (k+degreeShift c) (k+rowShift c) m d

theorem packed (hp : 3 ≤ c.p) (hk : 1 ≤ k) (hi : 2*m ≤ k+rowShift c)
    (hS : S < c.p-2) (hn : c.n = k+degreeShift c+(k+rowShift c)+(c.p-2)*m+S) :
    atMost c k m ∧ coeff c k m = countAt c k m S := by
  constructor
  · apply degree_le c (by omega)
    intro i he _
    have hh := Nat.mul_le_mul_left (c.p-2) (show m+1 ≤ i by omega)
    rw [Nat.mul_succ] at hh
    omega
  rw [countAt,number_cast]
  exact edge (by omega) (boundary_le c) (by omega) (by omega) hi (by omega) hn

def left (c : Center) (m v : ℕ) := countAt c (c.k-1) (m+1) v

def center (c : Center) (m v : ℕ) := countAt c c.k m (c.p-4+v)

def right (c : Center) (m v : ℕ) := countAt c (c.k+1) m (c.p-4+v-2)

theorem Strip.left (h : Strip c m v) :
    atMost c (c.k-1) (m+1) ∧ coeff c (c.k-1) (m+1) = Space.left c m v := by
  have hp := h.wide
  have hs := h.slots
  have hv := h.side
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hn := h.length
  apply packed (c:=c) (k:=c.k-1) (m:=m+1) (S:=v) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.mul_succ (c.p-2)]
  omega

theorem Strip.center (h : Strip c m v) :
    Top c c.k m ∧ coeff c c.k m = Space.center c m v := by
  have hp := h.wide
  have hs := h.slots
  have hv := h.side
  obtain ⟨ha,hb⟩ := packed (by omega) c.hk (by omega) (by omega) h.length
  refine ⟨⟨?_,ha⟩,hb⟩
  rw [coeff_iff c (by omega),if_neg (by omega)]
  have := h.length
  omega

theorem Strip.right (h : Strip c m v) :
    atMost c (c.k+1) m ∧ coeff c (c.k+1) m = Space.right c m v := by
  have hp := h.wide
  have hs := h.slots
  have hv := h.side
  have hr := h.room
  have hn := h.length
  exact packed (c:=c) (k:=c.k+1) (m:=m) (S:=c.p-4+v-2)
    (by omega) (by omega) (by omega) (by omega) (by omega)

end Patterns.Weighted.Space
