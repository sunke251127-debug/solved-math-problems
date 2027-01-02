import Patterns.AxisFlowBroadChange

/-!
# Controlling the mixed term in the score

In the real part estimate, use the leading root
minus its quadratic approximation, then charge
the real rotation error to the same budget.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_mixed (hr : 0 ≤ R) (hv : 0 ≤ v) (hd : 0 ≤ d) (he : R*v=u^2)
    (hy : |y| ≤ 2*d) (ha : ‖A-1‖ ≤ 2*v/3) (hb : ‖A-1+↑(v/2:ℝ)‖ ≤ 8/3*d*v) :
    let X := (↑(2*R:ℝ):ℂ)*((A-1)*(phaseUnit y-1))
    ‖X‖ ≤ 8/3*u^2*d ∧ |X.re| ≤ 38/3*u^2*d^2 := by
  have ht := broad_near_unit hy
  have hm := broad_cross hv hb ht.1 ht.2
  have hp : 0 ≤ 2*R := by positivity
  dsimp only
  rw [← he,norm_mul,norm_mul,Complex.norm_of_nonneg hp,Complex.re_ofReal_mul,
    abs_mul,abs_of_nonneg hp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul ha ht.1 (norm_nonneg _) (by positivity)) hr]
  linarith only [mul_le_mul_of_nonneg_left hm hr]

theorem broad_kernel_scalar (hh : 0 ≤ H) (hd : 0 ≤ d) (hl : d ≤ 1/20)
    (ha : ‖X‖ ≤ (H*u^2/3+u^2+3)*d^2)
    (hb : ‖Y‖ ≤ 8/3*u^2*d) (hc : |Y.re| ≤ 38/3*u^2*d^2) :
    ‖X-Y‖ ≤ (H+1)*(1+3*u^2)*d ∧ |(X-Y).re| ≤ (H+1)*(3+14*u^2)*d^2 := by
  constructor
  · apply (norm_sub_le _ _).trans
    have hp : 0 ≤ H*u^2/3+u^2+3 := by positivity
    linarith only [ha,hb,mul_le_mul_of_nonneg_right hl (mul_nonneg hp hd),hd,
      mul_nonneg hh hd,mul_nonneg (sq_nonneg u) hd,show 0 ≤ H*u^2*d by positivity]
  rw [Complex.sub_re]
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero,zero_sub,abs_neg]
  linarith only [(Complex.abs_re_le_norm _).trans ha,hc,mul_nonneg hh (sq_nonneg d),
    show 0 ≤ u^2*d^2 by positivity,show 0 ≤ H*u^2*d^2 by positivity]

end Patterns.Weighted.AxisFlow
