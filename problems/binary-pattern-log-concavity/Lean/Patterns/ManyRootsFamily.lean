import Patterns.ManyRootsCount
import Patterns.ManyRootsCorrection

/-!
# Three rows at the first dimer in the middle

The orientation enters through the shifts in T and through
the multiplicity slots. No case split over the run lengths
is necessary. Both neighbors have positive constant terms.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Axis Joint Space

variable {c : Center} {z : ℝ}

def total (c : Center) := c.k+degreeShift c+(c.k+rowShift c)
def slots (c : Center) := c.k+rowShift c-1-boundary c

structure FamilyAt (c : Center) : Prop where
  width : 6 ≤ c.p
  score : 11 ≤ c.k
  length : c.n = total c+(c.p-2)

theorem FamilyAt.headroom (h : FamilyAt c) :
    22 ≤ total c ∧ 9 ≤ slots c ∧ slots c ≤ total c := by
  have hk := h.score
  have hb := boundary_le c
  unfold total slots
  omega

theorem FamilyAt.low (h : FamilyAt c) :
    c.k-1+degreeShift c+(c.k-1+rowShift c) = total c-2 := by
  have hk := h.score
  unfold total
  omega

theorem high (c : Center) :
    c.k+1+degreeShift c+(c.k+1+rowShift c) = total c+2 := by
  unfold total
  omega

theorem FamilyAt.middle (h : FamilyAt c) (hz : 0 ≤ z) :
    c.row z c.k = pick c.n (total c)+(slots c:ℝ)*z := by
  have hp := h.width
  have hk := h.score
  have hn := h.length
  unfold total at hn
  have ha : atMost c c.k 1 := by
    apply top_bound (by omega : 2 ≤ c.p)
    omega
  rw [affine hz ha,coeff,coeff,show offset c=boundary c from rfl]
  rw [no_dimer (by omega : 2 ≤ c.p) (boundary_le c) (by omega : 1 ≤ c.k+degreeShift c)
    (by omega : 1 ≤ c.k+rowShift c) (by omega : c.p-2 < c.p) hn,
    on_edge (by omega : 2 ≤ c.p) (boundary_le c) (by omega : 1 ≤ c.k+degreeShift c)
      (by omega : 2 ≤ c.k+rowShift c) hn] <;> rfl

theorem FamilyAt.left (h : FamilyAt c) (hz : 0 ≤ z) :
    c.row z (c.k-1) = pick c.n (total c-2)-(slots c:ℝ)+coeff c (c.k-1) 1*z := by
  have hp := h.width
  have hk := h.score
  have hn := h.length
  have he := h.low
  have ht := h.headroom.1
  have ha : atMost c (c.k-1) 1 := by
    apply top_bound (by omega : 2 ≤ c.p)
    omega
  rw [affine hz ha,coeff,show offset c=boundary c from rfl,correction (by omega : 1 ≤ c.p) (boundary_le c)
    (by omega : 1 ≤ c.k-1+rowShift c)
    (by omega : c.n=c.k-1+degreeShift c+(c.k-1+rowShift c)+c.p),he,
    show c.k-1+rowShift c-boundary c=slots c by unfold slots; omega]

theorem FamilyAt.right (h : FamilyAt c) (hz : 0 ≤ z) :
    c.row z (c.k+1) = pick c.n (total c+2) := by
  have hp := h.width
  have hn := h.length
  have he := high c
  have ha : atMost c (c.k+1) 0 := by
    apply top_bound (by omega : 2 ≤ c.p)
    omega
  rw [constant hz ha,coeff,show offset c=boundary c from rfl,no_dimer (by omega : 2 ≤ c.p) (boundary_le c)
    (by omega : 1 ≤ c.k+1+degreeShift c) (by omega : 1 ≤ c.k+1+rowShift c)
    (by omega : c.p-4 < c.p)
    (by omega : c.n=c.k+1+degreeShift c+(c.k+1+rowShift c)+(c.p-4)),he]

theorem FamilyAt.slope (h : FamilyAt c) :
    (((slots c-1:ℕ):ℝ))*pick (total c-2) 2 ≤ coeff c (c.k-1) 1 := by
  have hp := h.width
  have hk := h.score
  have hn := h.length
  have he := h.low
  have ht := h.headroom.1
  have hu := two_spare (by omega : 3 ≤ c.p) (boundary_le c)
    (by omega : 1 ≤ c.k-1+degreeShift c) (by omega : 2 ≤ c.k-1+rowShift c)
    (by omega : c.n=c.k-1+degreeShift c+(c.k-1+rowShift c)+c.p)
  rw [he,show c.k-1+rowShift c-1-boundary c=slots c-1 by unfold slots; omega] at hu
  exact hu

end Patterns.Weighted.ManyRoots
