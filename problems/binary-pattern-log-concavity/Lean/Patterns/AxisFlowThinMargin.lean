import Patterns.AxisFlowThinApproximation

/-!
# The odd comparison outweighs the other root

The coefficients of the product of the slot
count, share power and trial power cancel. Both
alternatives in the choice of trial retain a
strict margin at profile six fifths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_positive (hr : 1000 ≤ R) (hg : 6/5 ≤ g) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hu : w < 1) (ht : 102/100*y ≤ w ∨ R*y ≤ 1/1000) :
    0 < (1-w)*(g-thinCost g (4*R*y))+thinCoeff R w-thinBound R w*thinCost 0 y := by
  have hp : 0 < R := by linarith only [hr]
  have hh : 0 < 8/100+397/100*R*w-403/100*R*y := by
    rcases ht with h|h
    · linarith only [mul_le_mul_of_nonneg_left h hp.le,mul_nonneg hp.le hy]
    linarith only [h,mul_nonneg hp.le hw]
  unfold thinCost thinCoeff thinBound
  linarith only [hh,mul_le_mul_of_nonneg_right hg (sub_pos.mpr hu).le,
    mul_le_mul_of_nonneg_right hr hw,mul_le_mul_of_nonneg_right hr hy,hw,hy]

theorem thin_diagonal (hr : 1000 ≤ R) (hg : 6/5 ≤ g) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hu : w < 1) (ht : 102/100*y ≤ w ∨ R*y ≤ 1/1000)
    (hl : 0 < L) (hm : |π*M-L| ≤ L*thinCost 0 y)
    (hc : |π*u-L*g| ≤ L*thinCost g (4*R*y)) :
    0 < (1-w)*u+thinCoeff R w*M := by
  have hb := mul_le_mul (thin_coeff (by linarith only [hr] : 4 ≤ R) hw) hm
    (abs_nonneg _) ((abs_nonneg _).trans (thin_coeff (by linarith only [hr] : 4 ≤ R) hw))
  rw [← abs_mul] at hb
  apply pos_of_mul_pos_right _ Real.pi_pos.le
  linarith only [mul_pos hl (thin_positive hr hg hy hw hu ht),
    mul_le_mul_of_nonneg_left (abs_le.mp hc).1 (sub_pos.mpr hu).le,(abs_le.mp hb).1]

end Patterns.Weighted.AxisFlow
