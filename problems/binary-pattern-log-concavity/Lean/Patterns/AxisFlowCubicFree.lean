import Patterns.AxisFlowCubicControl

/-!
# The geometric factor at the free endpoint

The same normalized geometric series controls both
the first-order part and the second-order correction
to the free mark.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem cubic_scale (X : ℂ) (a v b t : ℝ) :
    cubicError (↑a*X) (a*v) (a*b) t = ↑a*cubicError X v b t := by
  unfold cubicError
  push_cast
  ring

theorem cubic_free_identity (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    markFree x t-1=(Density.geom x:ℂ)*(markFree x t*(phaseUnit t-1)) := by
  have hn := norm_pos_iff.mp ((sub_pos.mpr hu).trans_le (wave_dist (arc_norm hx.le t)))
  have he : Density.geom x*(1-x)=x := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
  apply mul_right_cancel₀ hn
  rw [sub_mul,one_mul,mul_assoc (Density.geom x:ℂ),mul_right_comm (markFree x t),
    markFree,div_mul_cancel₀ _ hn,← mul_assoc,← Complex.ofReal_mul,he,
    Complex.ofReal_sub,Complex.ofReal_one]
  change 1-(x:ℂ)-(1-x*phaseUnit t)=x*(phaseUnit t-1)
  ring

theorem cubic_free_factor (hx : 0 < x) (hu : x < 1) (ht : 0 ≤ t)
    (hw : 1+Density.geom x ≤ w) : CubicFactor (markFree x t) (Density.geom x) w t := by
  obtain ⟨ha,hb⟩ := mark_free_norm hx hu t
  have hg := Density.geom_pos hx hu
  have hp : 0 ≤ w := by linarith
  constructor
  · rw [abs_of_nonneg ht] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  have hh := (((mark_unit t).factor ha hg.le hb).scale (Density.geom x)).error
  simp only [abs_of_nonneg hg.le,mul_one] at hh
  rw [cubic_free_identity hx hu,Complex.ofReal_mul,mul_comm (Density.geom x:ℂ) (t:ℂ),
    ← mul_assoc Complex.I]
  apply hh.trans
  have hq : Density.geom x*(1/2+Density.geom x) ≤ w*w :=
    mul_le_mul (by linarith) (by linarith) (by positivity) hp
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg t),sq_nonneg (w*t)]

end Patterns.Weighted.AxisFlow
