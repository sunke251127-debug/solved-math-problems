import Patterns.AxisFlowFibreGain
import Patterns.AxisClosed

/-!
# Width-two rows in all four orientations

The actual length loses one unit when the two starting
bits differ. Positivity of the upper neighbor supplies
the room for the fixed-degree estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {c : Center} {P K k i n : ℕ} {z : ℝ}

namespace Fibre

theorem literal (hp : c.p=2) (hz : 0 ≤ z) (i : ℕ) :
    c.row z i = fixed (c.atWeight z hz).model (c.n-offset c)
      (i+rowShift c) (i+degreeShift c) := by
  let w := c.atWeight z hz
  have ho : w.offset ≤ c.n := by
    have hn := c.hn
    unfold Family.offset
    split <;> omega
  change w.words c.n i = _
  rw [w.words_eq_entry c.n i c.hn,entry,row_shift,if_pos ho,
    show w.a+w.b=2 from hp]
  rfl

theorem room (hp : c.p=2) (hz : 0 ≤ z) (hj : 0 < c.row z (c.k+1)) :
    c.k+rowShift c+(c.k+degreeShift c)+1 ≤ c.n-offset c := by
  have hn := (c.support_fixed hz hp.ge (c.k+1)).mp hj
  cases hb : c.base <;> cases hs : c.start <;>
    simp [rowShift,degreeShift,offset,hb,hs] at hn ⊢ <;> omega

theorem literal_gain (hp : c.p=2) (hk : 4 ≤ c.k) (hz : 1 ≤ z)
    (hi : 0 < c.row z c.k) : (2-z)/3 < c.gap z := by
  have hz' : 0 ≤ z := zero_le_one.trans hz
  rcases (c.row_nonneg (c.k+1) hz').eq_or_lt with he|hj
  · rw [Center.gap,← he,mul_zero,zero_div,sub_zero,mul_one]
    linarith [Nat.cast_nonneg (α:=ℝ) c.k]
  have hb : (c.atWeight z hz').model.boundary=((decide (c.base ≠ c.start)).toNat:ℝ) := by
    cases hx : c.base <;> cases hy : c.start <;>
      simp [Family.model,Center.atWeight,hx,hy]
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hs : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  rw [literal hp hz'] at hi
  have h := gain (show 1 ≤ (c.atWeight z hz').model.z from hz) hb hk
    (by omega) (by omega) (by omega) (room hp hz' hj) hi
  rw [Center.gap,literal hp hz',literal hp hz',literal hp hz',
    show c.k-1+rowShift c=c.k+rowShift c-1 by omega,
    show c.k-1+degreeShift c=c.k+degreeShift c-1 by omega,
    show c.k+1+rowShift c=c.k+rowShift c+1 by omega,
    show c.k+1+degreeShift c=c.k+degreeShift c+1 by omega]
  exact h

end Fibre

end Patterns.Weighted.AxisFlow
