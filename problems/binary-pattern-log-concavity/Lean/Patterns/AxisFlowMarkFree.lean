import Patterns.AxisFlowMarkControl

/-!
# The marked free geometric step

The change of the geometric series is an ordinary
unit displacement times one bounded rational factor.
Use this factor also to bound the unmarked ratio.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

def markFree (x t : ℝ) := (↑(1-x):ℂ)/(1-arcPoint x t)

theorem mark_free_norm (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    ‖markFree x t‖ ≤ 1 ∧ ‖markFree x t-1‖ ≤ Density.geom x*|t| := by
  have hh := wave_dist (arc_norm hx.le t)
  have hn := (sub_pos.mpr hu).trans_le hh
  have he : arcPoint x t-x=(x:ℂ)*(phaseUnit t-1) := by
    rw [mul_sub,mul_one]
    rfl
  constructor
  · rw [markFree,norm_div,Complex.norm_of_nonneg (sub_pos.mpr hu).le]
    exact (div_le_one hn).mpr hh
  rw [markFree,div_sub_one (norm_pos_iff.mp hn),Complex.ofReal_sub,Complex.ofReal_one,
    sub_sub_sub_cancel_left,he,norm_div,norm_mul,Complex.norm_of_nonneg hx.le,Density.geom,
    div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (phase_unit_le _) hx.le)
    (sub_pos.mpr hu) hh

theorem mark_free_diff (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    phaseFree x t-1=↑(1+Density.geom x)*(markFree x t*(phaseUnit t-1)) := by
  have hn := norm_pos_iff.mp ((sub_pos.mpr hu).trans_le (wave_dist (arc_norm hx.le t)))
  have he : (1+Density.geom x)*(1-x)=1 := by
    have hs := sub_pos.mpr hu
    rw [Density.geom]
    field_simp <;> ring
  apply mul_right_cancel₀ hn
  rw [sub_mul,phase_free_den hx hu,one_mul,
    mul_assoc (↑(1+Density.geom x):ℂ),mul_right_comm (markFree x t),
    markFree,div_mul_cancel₀ _ hn,← mul_assoc,← Complex.ofReal_mul,he,Complex.ofReal_one,one_mul]
  change (1-(x:ℂ))*phaseUnit t-(1-x*phaseUnit t)=phaseUnit t-1
  ring

theorem mark_free_step (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    ‖phaseFree x t-1‖ ≤ (1+Density.geom x)*|t| := by
  have hg := Density.geom_pos hx hu
  rw [mark_free_diff hx hu,norm_mul,Complex.norm_of_nonneg (by positivity),norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (mark_free_norm hx hu t).1).trans
      (phase_unit_le _)) (by positivity)

theorem mark_free_eq (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    waveDelta x (arcPoint x t) = (phaseVar x:ℂ)*(markFree x t*(phaseUnit t-1)) := by
  have hg := Complex.ofReal_ne_zero.mpr (Density.geom_pos hx hu).ne'
  rw [phaseVar,Complex.ofReal_mul,mul_assoc,← mark_free_diff hx hu,phaseFree,mul_sub,
    mul_div_cancel₀ _ hg,mul_one,waveDelta]

end Patterns.Weighted.AxisFlow
