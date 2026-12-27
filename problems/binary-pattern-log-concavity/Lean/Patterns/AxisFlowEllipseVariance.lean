import Patterns.AxisFlowEllipsePairs

/-!
# The chord recovers the ordinary and mixing variances

The ordinary-step modulus uses the cosine difference,
and the imaginary component supplies the variance
from switching between the two tile types.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

open scoped Real

theorem ellipse_variance (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π) :
    ellipseChord p t^2*Density.variance p x ≤ 1-‖ellipseStep p x t‖^2 := by
  have hh := ellipse_average p (fun i => x^(i+1)) (phaseLength p x)
    (fun i => Real.cos (ellipseAngle p t i)) (fun i => Real.sin (ellipseAngle p t i))
    (ellipseChord p t) (fun _ => by positivity) (fun _ _ hi hj => ellipse_pair hp ht hl x hi hj)
  rw [phase_square_sum hp hx hu,phase_sum hx hu,phase_center_sum hp hx hu,
    ellipse_real_sum hp hx hu,ellipse_imag_sum hp hx hu t] at hh
  apply le_of_mul_le_mul_right _ (pow_pos (Density.words_pos hp hx hu) 2)
  rw [ellipse_norm]
  linarith only [hh]

theorem ellipse_spread (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (he : 0 < e) (hf : e < 1) (hd : 0 ≤ saddleLoss p x)
    (ht : 0 ≤ t) (hl : (p:ℝ)*t ≤ 2*π) :
    ellipseChord p t^2*(Density.spread p x e-phaseVar x) ≤ ellipseLoss e (ellipseStep p x t) := by
  have hh : 0 ≤ 1-e^2 := sub_nonneg.mpr (pow_le_one₀ he.le hf.le)
  rw [saddle_spread,ellipseLoss]
  unfold fixedSpread phaseVar
  linarith only [mul_le_mul_of_nonneg_left (ellipse_variance hp hx hu ht hl) he.le,
    mul_le_mul_of_nonneg_left (ellipse_imaginary hp hx hu hd ht hl) (mul_nonneg he.le hh)]

end Patterns.Weighted.AxisFlow
