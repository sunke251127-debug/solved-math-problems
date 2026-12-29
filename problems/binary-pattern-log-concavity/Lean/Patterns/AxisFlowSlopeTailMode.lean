import Patterns.AxisFlowSlopeTailSize

/-!
# A single bound for the three modes

Use the coefficient bound on the retained branch
and keep the same denominator for the level and the
ordinary step mark.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem SaddlePoint.slope_mode (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hn : 0 ≤ t) (ht : (c.p:ℝ)*|t| ≤ 2)
    (hh : PhysicalPair c.p x z t U V) (o : ArcSide) (m : WaveMode) :
    let M := slopeSize (waveSD c z x*t)/m.normalizer c z x*(Density.root c.p z x+boundary c)
    ‖m.level o c z x (arcPoint x t) (U-V) U‖ ≤ M ∧
      saddleScale c*‖m.step c x (arcPoint x t) (U-V) U‖ ≤ M := by
  have hp : 0 < c.p := c.hp
  obtain ⟨hx,hu⟩ := h.center.1
  have hv := wave_root_pos hp hx hu h.weight
  have ha := hh.bound hp hx hu h.weight
  have hb : ‖U+(boundary c:ℂ)‖ ≤ Density.root c.p z x+boundary c := by
    simpa only [Complex.norm_natCast] using
      (norm_add_le U (boundary c:ℂ)).trans (add_le_add ha le_rfl)
  obtain ⟨hl,_,hm⟩ := slope_size (mul_nonneg h.sd_pos.le hn)
  have hs := zero_lt_one.trans_le hm
  have hd := h.unit_pos
  dsimp only
  cases m with
  | count =>
    rw [WaveMode.level,WaveMode.step,show WaveMode.count.normalizer c z x=1 by rfl,
      div_one,norm_zero,mul_zero]
    exact ⟨hb.trans (le_mul_of_one_le_left (by positivity) hm),by positivity⟩
  | move =>
    rw [WaveMode.level,WaveMode.step,WaveMode.normalizer,norm_zero,mul_zero,norm_mul]
    exact ⟨mul_le_mul (h.move_size hn o) hb (norm_nonneg _) (by positivity),by positivity⟩
  | rate =>
    rw [WaveMode.level,WaveMode.step,show WaveMode.rate.normalizer c z x=1 by rfl,
      div_one,norm_mul,← mul_assoc]
    exact ⟨(h.amplitude_bound hr ht hh o).trans (mul_le_mul_of_nonneg_right hl (by positivity)),
      mul_le_mul (h.line_size hr hk hn ht hh) hb (norm_nonneg _) hs.le⟩

end Patterns.Weighted.AxisFlow
