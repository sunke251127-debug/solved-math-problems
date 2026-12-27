import Patterns.AxisFlowShortSeries
import Patterns.AxisFlowWordRow

/-!
# The same comparison at the three actual scores

The central row uses the lower bound and the two
neighbors use the upper bound. The original length
includes the orientation offset in each case.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space

variable {Z : ℝ} {P K p n k i j r s t : ℕ} {c : Center} {x z e : ℝ}

def degreeAt (c : Center) (i : ℕ) := (i+degreeShift c)+(i+rowShift c)

def rowError (c : Center) (t : ℕ) (x z : ℝ) := allowanceAt c.p t (c.k+2) x z

theorem bounds_at (ht : 2 ≤ t) (hp : t ≤ c.p) (hk : 2 ≤ c.k)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hz : 0 ≤ z)
    (hl : 2 ≤ (c.p:ℝ)*x) (hn : (c.n:ℝ)*x ≤ 2*(c.k:ℝ)-2)
    (ha : rowError c t x z ≤ 1) (hi : c.k-1 ≤ i) (hj : i ≤ c.k+1) :
    (1-rowError c t x z)*shifted c.n (degreeAt c i) 0 ≤ c.row z i ∧
    (1-rowError c t x z)*c.row z i ≤ shifted c.n (degreeAt c i) 0 := by
  have hm : i+rowShift c ≤ c.k+2 := by
    unfold rowShift
    split <;> omega
  have hu' : (c.n:ℝ)*x ≤ ↑((i+degreeShift c)+(i+rowShift c):ℕ) := by
    apply hn.trans
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 2*c.k ≤ (i+degreeShift c)+(i+rowShift c)+2 by omega)
  rw [← literal c hz i ((i+rowShift c)/2) le_rfl]
  exact ⟨series_lower (Space.boundary_le c) (by omega) hm hx hu hz hu' c.p,
    series_upper (Space.boundary_le c) (by omega) hm (by omega) ht hp hx hu hz hl hu' ha⟩

theorem neighbors_degree (c : Center) :
    2*c.k-2 ≤ degreeAt c (c.k-1) ∧ degreeAt c (c.k-1)+1 ≤ 2*c.k ∧
    degreeAt c c.k = degreeAt c (c.k-1)+2 ∧
    degreeAt c (c.k+1) = degreeAt c (c.k-1)+4 := by
  have hk := c.hk
  have h := (slot_range c).2.2
  unfold slotsAt orderAt at h
  unfold degreeAt
  omega

end Patterns.Weighted.AxisFlow
