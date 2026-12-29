import Patterns.AxisFlowFocusVelocity

/-!
# Controlling the larger root without a labeling assumption

In the range with a sufficiently large ordinary
share the second root stays away from one.
The centered product then controls the first
root to second order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem focus_distance (hh : ‖A-1‖*‖B-1‖ ≤ x) (hb : ‖B‖ ≤ 4/5) :
    ‖A-1‖ ≤ 5*x := by
  have ht := norm_sub_norm_le (1:ℂ) B
  rw [norm_one,norm_sub_rev] at ht
  have hl : 1/5 ≤ ‖B-1‖ := by linarith only [ht,hb]
  linarith only [hh,mul_le_mul_of_nonneg_left hl (norm_nonneg (A-1))]

theorem SaddlePoint.focus_product (h : SaddlePoint c z x)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖A-1‖*‖B-1‖ ≤ (waveSD c z x*t)^2/(slotsAt c:ℝ) := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hu h.weight
  have hv := Density.spread_pos (show 0 < c.p from c.hp) hx hu he hf
  rw [← h.standard]
  apply (hh.product (show 0 < c.p from c.hp) hx hu he hf).trans
  linarith only [mul_le_mul_of_nonneg_right (wave_ratio_range he hf).2.le
    (mul_nonneg (sq_nonneg t) hv.le)]

theorem PhysicalPair.other_cut
    (h : PhysicalPair p x z t U (phaseNative p x z t B)) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (ht : (p:ℝ)*|t| ≤ 2)
    (he : 1/4 ≤ Density.share p x z) : ‖B‖ ≤ 4/5 := by
  have hh := h.small hp hx hu hz ht he
  rw [phaseNative,norm_div,div_le_iff₀ (norm_pos_iff.mpr (phase_scale_ne hp hx hu hz t)),
    phase_scale_norm hp hx hu hz,mul_assoc,mul_div_cancel₀ _ (wave_root_pos hp hx hu hz).ne'] at hh
  exact hh.trans (mul_le_of_le_one_right (by norm_num)
    (show waveCut x t ≤ 1 from (wave_decay hu (arc_norm hx.le t)).2))

end Patterns.Weighted.AxisFlow
