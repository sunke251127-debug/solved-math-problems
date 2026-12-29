import Patterns.AxisFlowBellFreeMass

/-!
# The cubic error for the geometric step

The denominator correction is bounded using
its exact distance from the unit circle. Its
cost is proportional to the variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_free (hx : 0 < x) (hu : x < 1) (hg : 1+Density.geom x ≤ (p:ℝ))
    (ht : 0 ≤ t) :
    ‖phaseGeo x t-1+↑(t^2*phaseVar x/2:ℝ)‖ ≤ ((p:ℝ)*t)*(t^2*phaseVar x) := by
  have hv := outer_var_pos hx hu
  have hn := sub_pos.mpr hu
  have ha : x ≤ (1-x)*(p:ℝ) := by
    have he : (1-x)*Density.geom x=x := by rw [Density.geom,mul_div_cancel₀ _ hn.ne']
    linarith only [he,hn,mul_le_mul_of_nonneg_left hg hn.le]
  have hm := norm_sub_le ((phaseGeo x t-1)*(1-arcPoint x t)+↑((1-x)*(t^2*phaseVar x)/2:ℝ))
    ((↑(t^2*phaseVar x/2:ℝ):ℂ)*(x:ℂ)*(phaseUnit t-1))
  rw [← bell_residual,norm_mul,norm_mul (↑(t^2*phaseVar x/2:ℝ)*(x:ℂ)),norm_mul,
    Complex.norm_of_nonneg (by positivity : 0 ≤ t^2*phaseVar x/2),Complex.norm_of_nonneg hx.le] at hm
  apply le_of_mul_le_mul_right _ hn
  apply (mul_le_mul_of_nonneg_left (wave_dist (arc_norm hx.le t)) (norm_nonneg _)).trans
  apply hm.trans
  have hh := phase_unit_le t
  rw [abs_of_nonneg ht] at hh
  linarith only [bell_free_mass hx hu hg ht,
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ t^2*phaseVar x/2*x),
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ t^2*phaseVar x*t),
    show 0 ≤ (p:ℝ)*t*(1-x)*(t^2*phaseVar x) by positivity]

end Patterns.Weighted.AxisFlow
