import Patterns.AxisFlowPathLineEntry

/-!
# The literal counts in all four directions

Keep the degree restriction when the two ends differ. It is needed only for a boundary of size four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer PathSpectrum RowNewton WideRow

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

theorem Table.words (h : Table c.p z e b) (hp : 4 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 1 ≤ z) (hb' : b ≤ 2) (hg : e=true → b=0 ∧ 4 ≤ z)
    (hi : 0 < c.row z c.k) : 2/3-4*z/27 < c.gap z := by
  have hz' : 0 ≤ z := by linarith only [hz]
  have hy : 2/3-4*z/27 < (c.k:ℝ)+1 := by
    linarith only [hz,Nat.cast_nonneg (α:=ℝ) c.k]
  rcases (c.row_nonneg (c.k+1) hz').eq_or_lt with he|hj
  · rw [Center.gap,← he,mul_zero,zero_div,sub_zero,mul_one]
    exact hy
  have hb : (c.atWeight z hz').model.boundary=((decide (c.base ≠ c.start)).toNat:ℝ) := by
    cases hx : c.base <;> cases hy : c.start <;>
      simp [Family.model,Center.atWeight,hx,hy]
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hs : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  rw [WideRow.literal hz'] at hi
  have hdeg : decide (c.base ≠ c.start)=true → c.k+degreeShift c ≤ c.k := by
    cases hx : c.base <;> cases hy : c.start <;> simp [degreeShift,hx,hy]
  have h := Table.entry (r:=c.k+rowShift c) (s:=c.k+degreeShift c)
    (m:=(c.atWeight z hz').model) h hp hk hz hb' hg hb hdeg
    (by omega) (by omega) (by omega) (by omega) (show c.k+rowShift c-1+(c.k+degreeShift c) ≤ c.n-offset c by
      have hx := WideRow.room (by omega) hz' hj
      omega) hi
  rw [Center.gap,WideRow.literal hz',WideRow.literal hz',WideRow.literal hz',
    show c.k-1+rowShift c=c.k+rowShift c-1 by omega,
    show c.k-1+degreeShift c=c.k+degreeShift c-1 by omega,
    show c.k+1+rowShift c=c.k+rowShift c+1 by omega,
    show c.k+1+degreeShift c=c.k+degreeShift c+1 by omega]
  exact h

end PathLine

end Patterns.Weighted.AxisFlow
