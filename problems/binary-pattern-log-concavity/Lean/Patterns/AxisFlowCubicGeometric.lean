import Patterns.AxisFlowCubicFree

/-!
# Third order remainder for the geometric mark

The bound scales with the free variance, so it remains
effective when the radius tends to zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem cubic_unit (hw : 1 ≤ w) (ht : 0 ≤ t) :
    CubicControl (phaseUnit t-1) 1 1 w t := by
  constructor
  · rw [Complex.ofReal_one,mul_one,mul_one]
    exact (phase_quad t).trans (by linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg t)])
  rw [cubicError,Complex.ofReal_one,mul_one,one_mul,mul_one]
  have hh := bell_unit t
  rw [abs_of_nonneg ht] at hh
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_right
    (show 1 ≤ w^2 by nlinarith only [hw]) (show 0 ≤ t^3 by positivity)]

theorem cubic_free (hx : 0 < x) (hu : x < 1) (ht : 0 ≤ t)
    (hw : 1+Density.geom x ≤ w) :
    ‖cubicError (waveDelta x (arcPoint x t)) (phaseVar x) (cubicFree x) t‖ ≤
      8*w^2*t^3*phaseVar x := by
  have hg := Density.geom_pos hx hu
  have hp : 1 ≤ w := by linarith
  have hv : 0 ≤ phaseVar x := by unfold phaseVar; positivity
  have hh := (cubic_free_factor hx hu ht hw).product (by linarith) ht
    (by norm_num : (0:ℝ) ≤ 1) (cubic_unit hp ht)
  simp only [mul_one] at hh
  have he := cubic_scale (markFree x t*(phaseUnit t-1)) (phaseVar x) 1 (1+2*Density.geom x) t
  rw [mul_one] at he
  rw [mark_free_eq hx hu,cubicFree,he,norm_mul,Complex.norm_of_nonneg hv,mul_comm (8*w^2*t^3)]
  exact mul_le_mul_of_nonneg_left hh hv

end Patterns.Weighted.AxisFlow
