import Patterns.AxisFlowEllipseReflection

/-!
# The two real coordinates as trigonometric sums

Use the reflected angles so that the weighted sine
sum is nonnegative on the first positive arc.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped Real

def ellipseAngle (p : ℕ) (t : ℝ) (j : ℕ) :=
  ((p:ℝ)/2-((j:ℝ)+1))*t

theorem ellipse_series (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    (Density.words p x:ℂ)*ellipseStep p x t =
      ∑ j ∈ range p, (↑(x^(j+1)):ℂ)*phaseUnit (-ellipseAngle p t j) := by
  have hw := Complex.ofReal_ne_zero.mpr (Density.words_pos hp hx hu).ne'
  rw [ellipseStep,← mul_assoc,mul_div_cancel₀ _ hw,arcStep,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [phase_arc_power,mul_assoc,ellipseTurn,phase_shift,Nat.cast_add_one,ellipseAngle,
    show ((j:ℝ)+1+ -((p:ℝ)/2))*t= -(((p:ℝ)/2-(j+1))*t) by ring]

theorem ellipse_unit_re (u : ℝ) : (phaseUnit (-u)).re = Real.cos u := by
  rw [phaseUnit,mul_comm,Complex.exp_ofReal_mul_I_re,Real.cos_neg]

theorem ellipse_unit_im (u : ℝ) : (phaseUnit (-u)).im = -Real.sin u := by
  rw [phaseUnit,mul_comm,Complex.exp_ofReal_mul_I_im,Real.sin_neg]

theorem ellipse_real_sum (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    (∑ j ∈ range p, x^(j+1)*Real.cos (ellipseAngle p t j)) =
      Density.words p x*(ellipseStep p x t).re := by
  have he := congrArg Complex.re (ellipse_series hp hx hu t).symm
  simpa only [Complex.re_sum,Complex.re_ofReal_mul,ellipse_unit_re] using he

theorem ellipse_imag_sum (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    (∑ j ∈ range p, x^(j+1)*Real.sin (ellipseAngle p t j)) =
      -(Density.words p x*(ellipseStep p x t).im) := by
  have he := congrArg Complex.im (ellipse_series hp hx hu t)
  simp only [Complex.im_sum,Complex.im_ofReal_mul,ellipse_unit_im,mul_neg,sum_neg_distrib] at he
  rw [he,neg_neg]

end Patterns.Weighted.AxisFlow
