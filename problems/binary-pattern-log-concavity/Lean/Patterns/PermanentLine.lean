import Patterns.PermanentList

/-!
# A straight line on the entire nonnegative axis

No estimate at infinity is used in this identity. At each
listed length the right and middle counts are constant, and
only the left count contributes a linear term.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Axis Joint Finset

variable {c : Center} {P K k m : ℕ} {z : ℝ}

theorem truncated (h : Space.atMost c k m) (hz : 0 ≤ z) :
    c.row z k = ∑ i ∈ range (m+1), z^i*Space.coeff c k i := by
  let M := max m ((k+rowShift c)/2)
  have he := Space.truncate (p:=c.p) (b:=boundary c) (s:=k+degreeShift c)
    (n:=c.n) (r:=k+rowShift c) (a:=offset c) h (show m ≤ M from le_max_left _ _) z
  rw [Space.literal c hz k M (le_max_right _ _)] at he
  exact he.symm

theorem fixed (h : Space.atMost c k 0) (hz : 0 ≤ z) :
    c.row z k = Space.coeff c k 0 := by
  rw [truncated h hz]
  simp

theorem linear (h : Space.atMost c k 1) (hz : 0 ≤ z) :
    c.row z k = Space.coeff c k 0 + z*Space.coeff c k 1 := by
  rw [truncated h hz,sum_range_succ]
  simp

theorem affine (h : Space.Strip c 0 1) (hz : 0 ≤ z) :
    c.gap z = c.gap 0 - Space.speed c 1 0 0*z := by
  have hl : Space.atMost c (c.k-1) 1 := h.left.1
  unfold Center.gap Space.speed
  rw [linear hl hz,fixed h.center.1.bound hz,fixed h.right.1 hz,
    linear hl le_rfl,fixed h.center.1.bound le_rfl,fixed h.right.1 le_rfl]
  ring

theorem Listed.line (h : Listed P K c) (hz : 0 ≤ z) :
    c.gap z = c.gap 0 - rate P c.k c.base c.start*z := by
  rw [affine h.strip hz,speed h.strip h.scores.1,h.width]

theorem Listed.support (h : Listed P K c) (hz : 0 ≤ z) : 0 < c.row z c.k := by
  rw [fixed h.strip.center.1.bound hz]
  exact h.strip.center.1.pos

theorem Listed.descends (h : Listed P K c) : Slope.Descends P K c :=
  ⟨h.fits,fun _ hz => h.support hz,c.gap 0,Space.speed c 1 0 0,h.fast,
    fun _ hz => affine h.strip hz⟩

theorem Listed.crossing (h : Listed P K c) : ∃ t, Slope.Crossing P K c t := by
  obtain ⟨hp,_,hk,_⟩ := bounds h.parameters
  exact h.descends.crossing (by omega) (by omega)

end Patterns.Weighted.Permanent
