import Patterns.AxisFlowSlopeTailFrame

/-!
# A fixed power budget on either root

The larger root is selected by modulus. Both labelings use the same estimate, so the integral never has to choose a continuous root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem SaddlePoint.slope_power (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k)
    (ht : (c.p:ℝ)*|t| ≤ 2) (he : 1/4 ≤ Density.share c.p x z)
    (hu : 10 ≤ waveSD c z x*t)
    (hh : PhysicalPair c.p x z t (phaseNative c.p x z t A) (phaseNative c.p x z t B))
    (hy : ‖A‖ ≤ 1) (hc : ‖A-1‖*‖B-1‖ ≤ (waveSD c z x*t)^2/(slotsAt c:ℝ))
    (hp : ‖A‖^(slotsAt c-1)*(waveSD c z x*t/10)^46 ≤ 5/10^14)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    (‖h.atAngle d w m t‖-branchCost c)*(waveSD c z x*t/10)^46 ≤
      5/10^14*(trackBudget 4/m.normalizer c z x*(waveSD c z x*t/10)^4) := by
  obtain ⟨hx,hx'⟩ := h.center.1
  have hm := h.slope_frame hr hk ht hu hh hy hc d m w
  have hN := (h.normalizer_le hr hk m).1
  have hB : 0 < trackBudget 4 := by norm_num [trackBudget]
  have hb := h.branch_retain hr ht he hh d w m
  have hf := (norm_sub_norm_le (h.atAngle d w m t)
    (frameRead w m d c z x t A B)).trans hb
  have hv : ‖h.atAngle d w m t‖-branchCost c ≤ ‖frameRead w m d c z x t A B‖ :=
    by linarith only [hf]
  rw [frameRead,norm_mul] at hv
  have hw := hv.trans (mul_le_mul (frame_norm hx hx' _ _ _ _) hm
    (norm_nonneg _) (by positivity))
  apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (waveSD c z x*t/10)^46)).trans
  rw [mul_right_comm (‖A‖^(slotsAt c-1))]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

theorem SaddlePoint.slope_tail (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k)
    (ht : (c.p:ℝ)*|t| ≤ 2) (he : 1/4 ≤ Density.share c.p x z)
    (hu : 10 ≤ waveSD c z x*t) (d : ArcSide) (m : WaveMode) (w : WavePart) :
    (‖h.atAngle d w m t‖-branchCost c)*(waveSD c z x*t/10)^46 ≤
      5/10^14*(trackBudget 4/m.normalizer c z x*(waveSD c z x*t/10)^4) := by
  obtain ⟨A,B,hh⟩ := phase_roots c.p x (Density.share c.p x z) t
  obtain ⟨hx,hx'⟩ := h.center.1
  have hh' := h.focus_product hh
  obtain ⟨ha,hb⟩ := h.root_tail hr.2.1 ht (hu.trans (le_abs_self _)) hh
  obtain ⟨hy,hg⟩ := hh.cut (show 0 < c.p from c.hp) hx hx' h.weight
  have hw : waveCut x t ≤ 1 := (wave_decay hx' (arc_norm hx.le t)).2
  rcases hh.by_modulus (show 0 < c.p from c.hp) hx hx' h.weight with hs|hs
  · exact h.slope_power hr hk ht he hu hs (hy.trans hw) hh' ha d m w
  rw [mul_comm (‖A-1‖)] at hh'
  exact h.slope_power hr hk ht he hu hs (hg.trans hw) hh' hb d m w

end Patterns.Weighted.AxisFlow
