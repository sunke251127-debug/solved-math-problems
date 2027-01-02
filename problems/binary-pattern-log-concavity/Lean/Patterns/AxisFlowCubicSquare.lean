import Patterns.AxisFlowCubicNear

/-!
# Linear approximation to the squared gap

The ordinary term has zero linear part after centering.
The complementary term is a single phase. Both quadratic
remainders fit under the same squared step bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem cubic_square_control (ha : PhaseControl A t v) (hv : v ≤ w^2)
    (he : 0 ≤ e) (hf : e ≤ 1) (hd : 0 ≤ d) (hw : 2*d ≤ w) :
    ‖(e:ℂ)*A^2+↑(1-e:ℝ)*phaseUnit (2*d*t)-1-Complex.I*↑(2*((1-e)*d)*t)‖ ≤
      (w*t)^2 := by
  have h₁ : ‖A^2-1‖ ≤ (w*t)^2 := by
    rw [sq]
    exact (ha.mul ha).2.trans (by linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg t)])
  have h₂ : ‖phaseUnit (2*d*t)-1-Complex.I*↑(2*d*t)‖ ≤ (w*t)^2 := by
    apply (phase_quad _).trans
    rw [mul_pow (2*d),mul_pow w]
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hw 2) (sq_nonneg t),sq_nonneg (w*t)]
  rw [show (e:ℂ)*A^2+↑(1-e:ℝ)*phaseUnit (2*d*t)-1-Complex.I*↑(2*((1-e)*d)*t) =
      (e:ℂ)*(A^2-1)+↑(1-e:ℝ)*(phaseUnit (2*d*t)-1-Complex.I*↑(2*d*t)) by push_cast; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg he,Complex.norm_of_nonneg (sub_nonneg.mpr hf)]
  linarith only [mul_le_mul_of_nonneg_left h₁ he,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hf)]

theorem PhysicalPair.cubic_linear (h : PhysicalPair p x z t U V)
    (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (hd : 0 < saddleLoss p x)
    (hv : phaseVar x ≤ (p:ℝ)^2) :
    ‖cubicGap p x z t U V^2-1-Complex.I*↑(2*cubicDrift p x z*t)‖ ≤ ((p:ℝ)*t)^2 := by
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  rw [h.cubic_square hp hx hu hz,cubicDrift]
  apply cubic_square_control (phase_short_control hp hx hu t)
    ((bell_var_bound hp hx hu).trans hv) (sq_nonneg _) (pow_le_one₀ he.le hf.le) hd.le
  have hh := Density.mean_nonneg hp hx hu
  unfold saddleLoss Density.cost
  linarith only [hh]

end Patterns.Weighted.AxisFlow
