import Patterns.AxisFlowOuterSinh
import Patterns.AxisFlowEllipseFree

/-!
# The geometric width as an algebraic quantity

Its square is the squared pattern width divided
by the variance of a free geometric step. The
logarithmic saddle cutoff gives an eleventh
power bound on this square.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def outerScale (p : ℕ) (x : ℝ) := (p:ℝ)^2/phaseVar x

theorem outer_var_eq (hu : x < 1) : phaseVar x=x/(1-x)^2 := by
  have hd := sub_pos.mpr hu
  unfold phaseVar Density.geom
  field_simp <;> ring

theorem outer_var_pos (hx : 0 < x) (hu : x < 1) : 0 < phaseVar x := by
  have hd := sub_pos.mpr hu
  rw [outer_var_eq hu]
  positivity

theorem outer_scale_pos (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    0 < outerScale p x := div_pos (by positivity) (outer_var_pos hx hu)

theorem outer_scale_eq (p : ℕ) (hx : 0 < x) (hu : x < 1) :
    outerScale p x=(2*(p:ℝ)*Real.sinh (-(Real.log x/2)))^2 := by
  have hh : Real.exp (Real.log x/2)^2 = x := by
    rw [sq,← Real.exp_add,add_halves,Real.exp_log hx]
  have ht := Real.exp_pos (Real.log x/2)
  have he : 2*(p:ℝ)*Real.sinh (-(Real.log x/2)) =
      (p:ℝ)*(1-x)/Real.exp (Real.log x/2) := by
    rw [Real.sinh_eq,neg_neg,Real.exp_neg]
    field_simp
    linarith only [congrArg (fun t => (p:ℝ)*t) hh]
  have hd := sub_pos.mpr hu
  rw [outerScale,outer_var_eq hu,he,div_pow,hh]
  field_simp <;> ring

theorem SaddlePoint.outer_scale (h : SaddlePoint c z x) (hr : h.range) :
    outerScale c.p x^11 ≤ 55^22*((c.k:ℝ)+2)^2 := by
  have ht : 0 ≤ -(Real.log x/2) := by
    linarith only [Real.log_neg h.center.1.1 h.center.1.2]
  have hv := Real.sinh_nonneg_iff.mpr ht
  rw [outer_scale_eq c.p h.center.1.1 h.center.1.2,← pow_mul]
  apply (pow_le_pow_left₀ (by positivity) (outer_width hr.1 ht) (2*11)).trans
  rw [mul_pow,← Real.exp_nat_mul,← Real.exp_log (show 0 < (c.k:ℝ)+2 by positivity),
    ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  push_cast
  linarith only [h.tilt hr]

end Patterns.Weighted.AxisFlow
