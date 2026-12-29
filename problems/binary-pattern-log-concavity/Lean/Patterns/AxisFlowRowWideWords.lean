import Patterns.AxisFlowRowWideGain
import Patterns.AxisClosed

/-!
# Return to the finite word counts

The translation works at every width from four on
and for either initial letter.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Conv RowNewton

variable {c : Center} {z : ℝ}

local infixr:67 " ⊛ " => convolve

namespace WideRow

theorem literal (hz : 0 ≤ z) (i : ℕ) :
    c.row z i = entryAt (c.atWeight z hz).model c.p (c.n-offset c)
      (i+rowShift c) (i+degreeShift c) := by
  let w := c.atWeight z hz
  have ho : w.offset ≤ c.n := by
    have hn := c.hn
    unfold Family.offset
    split <;> omega
  change w.words c.n i = _
  rw [w.words_eq_entry c.n i c.hn,entry,row_shift,if_pos ho,
    show w.a+w.b=c.p from rfl]
  rfl

theorem room (hp : 4 ≤ c.p) (hz : 0 ≤ z) (hj : 0 < c.row z (c.k+1)) :
    c.k+rowShift c+(c.k+degreeShift c)+1 ≤ c.n-offset c := by
  have hn := (c.support_fixed hz (by omega) (c.k+1)).mp hj
  cases hb : c.base <;> cases hs : c.start <;>
    simp [rowShift,degreeShift,offset,hb,hs] at hn ⊢ <;> omega

theorem literal_gain (ht : Certified c.p z) (hp : 4 ≤ c.p) (hk : 4 ≤ c.k) (hz : 1 ≤ z)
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
  rw [literal hz'] at hi
  have h := gain (m:=(c.atWeight z hz').model) ht hp (show 1 ≤ (c.atWeight z hz').model.z from hz) hb hk
    (by omega) (by omega) (by omega) (by omega) (show c.k+rowShift c-1+(c.k+degreeShift c) ≤ c.n-offset c by
      have hx := room hp hz' hj
      omega) hi
  rw [Center.gap,literal hz',literal hz',literal hz',
    show c.k-1+rowShift c=c.k+rowShift c-1 by omega,
    show c.k-1+degreeShift c=c.k+degreeShift c-1 by omega,
    show c.k+1+rowShift c=c.k+rowShift c+1 by omega,
    show c.k+1+degreeShift c=c.k+degreeShift c+1 by omega]
  exact h

end WideRow

end Patterns.Weighted.AxisFlow
