import Patterns.AxisFlowEllipseComponents

/-!
# A lower bound for the imaginary part

The mean displacement of the ordinary step from
the midpoint is exactly the saddle loss. No
third-moment remainder is needed here.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped Real

theorem ellipse_signed (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π) :
    ellipseChord p t*saddleLoss p x ≤ -(ellipseStep p x t).im := by
  have hh := ellipse_excess_sum hp hx hu ht hl
  have he (j : ℕ) : ellipseExcess p t (j+1)*x^(j+1) =
      x^(j+1)*Real.sin (ellipseAngle p t j) -
      (ellipseChord p t*((p:ℝ)/2)*x^(j+1)-
        ellipseChord p t*(((j:ℝ)+1)*x^(j+1))) := by
    rw [ellipseExcess,ellipseAngle,Nat.cast_add_one]
    ring
  simp only [he,sum_sub_distrib,← mul_sum,phase_sum hx hu,phase_first hp hx hu,
    ellipse_imag_sum hp hx hu t] at hh
  apply le_of_mul_le_mul_right _ (Density.words_pos hp hx hu)
  unfold saddleLoss Density.cost
  linarith only [hh]

theorem ellipse_imaginary (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (hd : 0 ≤ saddleLoss p x) (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π) :
    ellipseChord p t^2*saddleLoss p x^2 ≤ (ellipseStep p x t).im^2 := by
  have hv := pow_le_pow_left₀ (mul_nonneg (ellipse_chord_nonneg ht hl) hd)
    (ellipse_signed hp hx hu ht hl) 2
  rwa [mul_pow,neg_sq] at hv

end Patterns.Weighted.AxisFlow
