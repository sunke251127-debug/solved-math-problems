import Patterns.AxisFlowFocusDisplacement

/-!
# A quadratic bound for all count amplitudes

The count has no step marking. Its amplitude can
be controlled with the pressure profile in place
of the squared pattern width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def focusBudget (b : ℝ) := 4400*(1+b^2)

theorem focus_square (hx : 0 ≤ x) (hu : 10 ≤ u) (ht : 0 ≤ t)
    (hb : t ≤ 5/16*u^2+x*u) : 2*(1+t)^2 ≤ focusBudget x*(u/10)^4 := by
  have hm := pow_le_pow_left₀ (by positivity) (focus_increase hx hu hb) 2
  have he : 2*(33*(1+x))^2 ≤ focusBudget x := by
    unfold focusBudget
    linarith only [sq_nonneg (1-x),sq_nonneg x]
  apply le_trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_pow (33*(1+x)),← pow_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem SaddlePoint.focus_norm (h : SaddlePoint c z x)
    (ht : (c.p:ℝ)*|t| ≤ 2)
    (hh : PhysicalPair c.p x z t (phaseNative c.p x z t A) (phaseNative c.p x z t B))
    (hy : ‖A‖ ≤ 1) (d : ArcSide) (w : WavePart) :
    ‖frameAmp w .count d c z x t A B‖ ≤
      2*(1+saddleScale c*‖A*phaseUnit (AxisPressure.speed c.p z x*t)-1‖)^2 := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hr := wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight
  have he := h.edge_control (hh.separated (show 0 < c.p from c.hp) hx hu h.weight ht)
  have hn := (show 0 < Density.root c.p z x+boundary c by positivity).trans_le he
  have hs : ‖phaseNative c.p x z t A+(boundary c:ℂ)‖ ≤ Density.root c.p z x+boundary c := by
    simpa only [Complex.norm_natCast] using
      (norm_add_le (phaseNative c.p x z t A) (boundary c:ℂ)).trans
        (add_le_add (hh.bound (show 0 < c.p from c.hp) hx hu h.weight) le_rfl)
  have hv : ‖A*phaseUnit (AxisPressure.speed c.p z x*t)‖ ≤ 1 := by
    rwa [norm_mul,phase_norm_one,mul_one]
  have hj : saddleScale c*‖(0:ℂ)‖ ≤ Density.root c.p z x+boundary c := by
    rw [norm_zero,mul_zero]
    positivity
  simp only [frameAmp,WaveMode.level,WaveMode.step]
  rw [norm_div,div_le_iff₀ (by linarith only [hn])]
  apply (mark_form w (saddle_scale_pos c).le hv le_rfl hs hj).trans
  linarith only [mul_le_mul_of_nonneg_left he
    (sq_nonneg (1+saddleScale c*‖A*phaseUnit (AxisPressure.speed c.p z x*t)-1‖))]

end Patterns.Weighted.AxisFlow
