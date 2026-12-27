import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Patterns.AxisFlowWaveScaled

/-!
# A hyperbolic inequality for the geometric width

The difference between a dilated hyperbolic sine
and the dilation of its value is increasing on
the full real line.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem outer_sinh (hx : 0 ≤ x) (ha : 1 ≤ y) :
    y*Real.sinh x ≤ Real.sinh (y*x) := by
  have hy := zero_lt_one.trans_le ha
  have hd (t : ℝ) : HasDerivAt (fun u => Real.sinh (y*u)-y*Real.sinh u)
      (Real.cosh (y*t)*y-y*Real.cosh t) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul y).sinh.sub
      ((Real.hasDerivAt_sinh t).const_mul y))
  have hh (t : ℝ) : 0 ≤ Real.cosh (y*t)*y-y*Real.cosh t := by
    have hu : Real.cosh t ≤ Real.cosh (y*t) := by
      rw [Real.cosh_le_cosh,abs_mul,abs_of_pos hy]
      exact le_mul_of_one_le_left (abs_nonneg t) ha
    rw [mul_comm (Real.cosh _),← mul_sub]
    exact mul_nonneg hy.le (sub_nonneg.mpr hu)
  have hm := monotone_of_hasDerivAt_nonneg hd (show 0 ≤
    (fun t => Real.cosh (y*t)*y-y*Real.cosh t) from hh)
  simpa only [mul_zero,Real.sinh_zero,sub_self,sub_nonneg] using hm hx

theorem outer_width (hp : 55 ≤ p) (ht : 0 ≤ t) :
    2*(p:ℝ)*Real.sinh t ≤ 55*Real.exp ((p:ℝ)/55*t) := by
  have hh : (55:ℝ) ≤ p := by exact_mod_cast hp
  have ha := outer_sinh ht (show 1 ≤ (p:ℝ)/55 by linarith only [hh])
  have he := Real.sinh_eq ((p:ℝ)/55*t)
  linarith only [ha,he,Real.exp_pos (-((p:ℝ)/55*t))]

end Patterns.Weighted.AxisFlow
