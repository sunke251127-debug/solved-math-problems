import Patterns.AxisFlowTipEntry

/-!
# Boundary degree and orientation of actual words

The two starting bits differ precisely in the cases that
allow an extra boundary term. Then the degree shift is zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer RowNewton WideRow

variable {p k s n a b i j q w u v t d r l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}
variable {Z : ℝ} {m : Model Z} {bnd : Bool}

namespace Third

theorem middle (hp : c.p=4 ∨ c.p=5) (hk : 4 ≤ c.k) (hz : 1 < z) (hu : z ≤ 3/2)
    (hi : 0 < c.row z c.k) : target z < c.gap z := by
  have hz' : 0 ≤ z := by linarith
  have hy : target z < (c.k:ℝ)+1 := by linarith [line hz.le,Nat.cast_nonneg (α:=ℝ) c.k]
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
  have h := wide_entry (r:=c.k+rowShift c) (s:=c.k+degreeShift c)
    (m:=(c.atWeight z hz').model) hp hk hz hu hb hdeg
    (by omega) (by omega) (by omega) (by omega) (show c.k+rowShift c-1+(c.k+degreeShift c) ≤ c.n-offset c by
      have hx := WideRow.room (by omega) hz' hj
      omega) hi
  rw [Center.gap,WideRow.literal hz',WideRow.literal hz',WideRow.literal hz',
    show c.k-1+rowShift c=c.k+rowShift c-1 by omega,
    show c.k-1+degreeShift c=c.k+degreeShift c-1 by omega,
    show c.k+1+rowShift c=c.k+rowShift c+1 by omega,
    show c.k+1+degreeShift c=c.k+degreeShift c+1 by omega]
  exact h

end Third

end Patterns.Weighted.AxisFlow
