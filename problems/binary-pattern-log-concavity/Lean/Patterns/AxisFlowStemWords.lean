import Patterns.AxisFlowStemGain

/-!
# Width-one words throughout the third-score interval

The upper neighbor may vanish. In that case the gap is
k+1, which is already larger than the target. Otherwise the
common comparison applies with the actual boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial Axis Joint

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}
variable {c : Center}

namespace Stem

theorem literal (hp : c.p=1) (hz : 0 ≤ z) (j : ℕ) :
    c.row z j = fixed (c.atWeight z hz).model (c.n-offset c)
      (j+rowShift c) (j+degreeShift c) := by
  rw [WideRow.literal hz,hp]
  rfl

theorem one (hp : c.p=1) (hk : 4 ≤ c.k) (hz : 1 ≤ z) (hw : z ≤ 9/2)
    (hi : 0 < c.row z c.k) : Third.target z < c.gap z := by
  have hz' : 0 ≤ z := zero_le_one.trans hz
  rcases (c.row_nonneg (c.k+1) hz').eq_or_lt with he|hj
  · rw [Center.gap,← he,mul_zero,zero_div,sub_zero,mul_one]
    linarith only [Third.line hz,hz,Nat.cast_nonneg (α:=ℝ) c.k]
  have hb : (c.atWeight z hz').model.boundary=((decide (c.base ≠ c.start)).toNat:ℝ) := by
    cases hx : c.base <;> cases hy : c.start <;>
      simp [Family.model,Center.atWeight,hx,hy]
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hs : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  have h₀ : decide (c.base ≠ c.start)=false → c.k+rowShift c=c.k := by
    cases hx : c.base <;> cases hy : c.start <;> simp [rowShift,hx,hy]
  have h₁ : decide (c.base ≠ c.start)=true → c.k+degreeShift c=c.k := by
    cases hx : c.base <;> cases hy : c.start <;> simp [degreeShift,hx,hy]
  rw [literal hp hz'] at hi
  rw [literal hp hz',show c.k+1+rowShift c=c.k+rowShift c+1 by omega,
    show c.k+1+degreeShift c=c.k+degreeShift c+1 by omega] at hj
  rw [Center.gap,literal hp hz',literal hp hz',literal hp hz',
    show c.k-1+rowShift c=c.k+rowShift c-1 by omega,
    show c.k-1+degreeShift c=c.k+degreeShift c-1 by omega,
    show c.k+1+rowShift c=c.k+rowShift c+1 by omega,
    show c.k+1+degreeShift c=c.k+degreeShift c+1 by omega]
  exact fixed_gain (m:=(c.atWeight z hz').model) hz hw hb hk (by omega) (by omega)
    (by omega) (by omega) h₀ h₁ hi hj

end Stem

end Patterns.Weighted.AxisFlow
