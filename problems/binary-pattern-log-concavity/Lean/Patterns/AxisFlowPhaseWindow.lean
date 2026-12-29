import Patterns.AxisFlowPhaseOriginal
import Patterns.AxisFlowWaveSpan

/-!
# Uniform root separation through ten standardized units

This estimate uses no upper bound on the width,
score or tilt. The two roots are divided by the
same complex factor to recover the original waves.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem SaddlePoint.sd_square (h : SaddlePoint c z x) :
    waveSD c z x^2 = (slotsAt c:ℝ)*Density.spread c.p x (Density.share c.p x z) := by
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  rw [waveSD,mul_pow,saddle_scale_sq,Real.sq_sqrt
    (Density.spread_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 he hf).le]

theorem SaddlePoint.standard (h : SaddlePoint c z x) (t : ℝ) :
    t^2*Density.spread c.p x (Density.share c.p x z) =
      (waveSD c z x*t)^2/(slotsAt c:ℝ) := by
  rw [mul_pow,h.sd_square,eq_div_iff (slots_pos c).ne']
  ring

theorem SaddlePoint.window (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) :
    t^2*Density.spread c.p x (Density.share c.p x z) ≤
      3*(1+waveRatio (Density.share c.p x z))/8 := by
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hs : (278:ℝ) ≤ slotsAt c := by exact_mod_cast hk.trans (slot_range c).1
  have hv := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hv
  rw [h.standard,div_le_iff₀ (slots_pos c)]
  linarith only [hv,hs,mul_pos (wave_ratio_range he hf).1 (slots_pos c)]

theorem SaddlePoint.central_pair (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖A-1‖ ≤ 2*(waveSD c z x*t)^2/(3*slotsAt c) ∧
      3/4 ≤ ‖B-1‖ ∧ 1/2 ≤ ‖A-B‖ := by
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hr := (wave_ratio_range he hf).1
  obtain ⟨ha,hb,hd⟩ := hh.distance (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 he hf (h.window hk ht)
  refine ⟨ha.trans_eq ?_,by linarith only [hr,hb],by linarith only [hr,hd]⟩
  rw [h.standard]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Patterns.Weighted.AxisFlow
