import Patterns.AxisFlowTranslate

/-!
# All four boundary conditions on the same length axis

The length argument may now vary independently of the
center. The original boundary slot is retained in the mix
and the difference identity works for all four orientations.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter Topology

variable {z : ℝ}

def atLength (f : Layer) (c : Center) (n i : ℕ) (z : ℝ) :=
  mix f (boundary c) c.p n (i+degreeShift c) (i+rowShift c) (offset c) z

def leading (c : Center) (n i : ℕ) (z : ℝ) :=
  front main (boundary c) c.p n (i+degreeShift c) (i+rowShift c) (offset c) z

theorem row_eq {Z : ℝ} (m : Model Z) (p n s r a : ℕ) (ha : a ≤ n) :
    mix main m.boundary p n s r a m.z = row m p s n r a := by
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le ha
  rw [h,Nat.add_comm a,row_shift,if_pos (by omega),Nat.add_sub_cancel,row_decomp]
  have hh (i : ℕ) : main p (u+a) s i a m.z = plain m p i u s := by
    have ht := move p u s i 0 a m.z
    rw [zero_add] at ht
    exact ht.trans (kernel_eq m p u s i 0)
  simp only [mix,front,hh]

theorem original (c : Center) (i : ℕ) (hz : 0 ≤ z) :
    atLength main c c.n i z = c.row z i := by
  let w := c.atWeight z hz
  have he : (boundary c:ℝ) = w.model.boundary := by
    simp only [boundary,w,Center.atWeight,Family.model]
    split <;> simp
  have hh : offset c ≤ c.n := by
    have := c.hn
    unfold offset
    split <;> omega
  unfold atLength
  rw [he]
  change mix main w.model.boundary c.p c.n _ _ (offset c) w.model.z = w.words c.n i
  rw [row_eq w.model _ _ _ _ _ hh,w.words_eq_entry _ _ c.hn]
  rfl

theorem is_derivative (c : Center) (n i : ℕ) (z : ℝ) :
    HasDerivAt (atLength main c n i) (atLength marked c n i z) z :=
  lift_mark _ _ _ _ _ _ _

theorem derivative_eq (c : Center) (i : ℕ) (hz : 0 < z) :
    atLength marked c c.n i z = AxisBand.raw c i 1 z / z := by
  apply (is_derivative c c.n i z).unique
  apply (AxisBand.row_deriv c i hz).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with y hy
  exact original c i (show 0 < y from hy).le

end Patterns.Weighted.AxisFlow
