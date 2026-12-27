import Patterns.AxisFlowFocusOther

/-!
# Displacement of a neighboring count

Separate the mean-speed phase from the centered
root. The displacement in standardized units
is linear in the speed and has a quadratic remainder.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem focus_unit (A : ℂ) (u : ℝ) :
    ‖A*phaseUnit u-1‖ ≤ ‖A-1‖+|u| := by
  have hh := norm_add_le ((A-1)*phaseUnit u) (phaseUnit u-1)
  rw [show (A-1)*phaseUnit u+(phaseUnit u-1)=A*phaseUnit u-1 by ring,
    norm_mul,phase_norm_one,mul_one] at hh
  exact hh.trans (add_le_add le_rfl (phase_unit_le _))

theorem SaddlePoint.focus_displacement (h : SaddlePoint c z x)
    (hk : 278 ≤ c.k) (ht : 0 ≤ t)
    (ha : ‖A-1‖ ≤ 5*((waveSD c z x*t)^2/(slotsAt c:ℝ))) :
    saddleScale c*‖A*phaseUnit (AxisPressure.speed c.p z x*t)-1‖ ≤
      (5/16)*(waveSD c z x*t)^2+focusDrift c z x*(waveSD c z x*t) := by
  have hs := saddle_scale_pos c
  have hf : saddleScale c*‖A-1‖ ≤ 5/16*(waveSD c z x*t)^2 := by
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_div_assoc,le_div_iff₀ (slots_pos c)] at ha
    rw [← mul_assoc,← sq,saddle_scale_sq]
    linarith only [ha,mul_le_mul_of_nonneg_right (focus_scale hk) (sq_nonneg (waveSD c z x*t))]
  apply (mul_le_mul_of_nonneg_left (focus_unit _ _) hs.le).trans
  rw [abs_of_nonneg (mul_nonneg h.focus_speed.le ht),mul_add,h.drift_mul]
  exact add_le_add hf le_rfl

theorem focus_increase (hx : 0 ≤ x) (hu : 10 ≤ u)
    (ht : t ≤ 5/16*u^2+x*u) : 1+t ≤ 33*(1+x)*(u/10)^2 := by
  have hh : 0 ≤ u := by linarith only [hu]
  have he := mul_le_mul_of_nonneg_left hu hh
  linarith only [ht,hu,he,mul_le_mul_of_nonneg_left he hx,mul_nonneg hx hh]

end Patterns.Weighted.AxisFlow
