import Patterns.AxisFlowRowThreeError
import Patterns.AxisClosed

/-!
# Width three in the word model

Only the zero upper neighbor has to be treated
separately. Otherwise the required room follows
from the exact support formula.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Conv

variable {c : Center} {z : ℝ}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem literal (hp : c.p=3) (hz : 0 ≤ z) (i : ℕ) :
    c.row z i = value (c.atWeight z hz).model (c.n-offset c)
      (i+rowShift c) (i+degreeShift c) := by
  let w := c.atWeight z hz
  have ho : w.offset ≤ c.n := by
    have hn := c.hn
    unfold Family.offset
    split <;> omega
  change w.words c.n i = _
  rw [w.words_eq_entry c.n i c.hn,entry,row_shift,if_pos ho,
    show w.a+w.b=3 from hp]
  rfl

theorem room (hp : c.p=3) (hz : 0 ≤ z) (hj : 0 < c.row z (c.k+1)) :
    c.k+rowShift c+(c.k+degreeShift c)+1 ≤ c.n-offset c := by
  have hn := (c.support_fixed hz (by omega) (c.k+1)).mp hj
  cases hb : c.base <;> cases hs : c.start <;>
    simp [rowShift,degreeShift,offset,hb,hs] at hn ⊢ <;> omega

theorem literal_gain (hp : c.p=3) (hk : 4 ≤ c.k) (hz : 1 ≤ z)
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
    (by omega) (by omega) (by omega) (show c.k+rowShift c-1+(c.k+degreeShift c) ≤ c.n-offset c by
      have hx := room hp hz' hj
      omega) hi
  rw [Center.gap,literal hp hz',literal hp hz',literal hp hz',
    show c.k-1+rowShift c=c.k+rowShift c-1 by omega,
    show c.k-1+degreeShift c=c.k+degreeShift c-1 by omega,
    show c.k+1+rowShift c=c.k+rowShift c+1 by omega,
    show c.k+1+degreeShift c=c.k+degreeShift c+1 by omega]
  exact h

end RowNewton

end Patterns.Weighted.AxisFlow
