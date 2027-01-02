import Patterns.AxisFlowMarkCeiling

/-!
# A pointwise bound using the dominant power

The geometric and phase factors have modulus
at most one. Only one root needs an explicit
power estimate when the share is at least a quarter.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem frame_norm (hx : 0 < x) (hu : x < 1) (c : Center) (z t : ℝ) (A : ℂ) :
    ‖framePower c x z t A‖ ≤ ‖A‖^(slotsAt c-1) := by
  have hw : ‖phaseFree x t‖ ≤ 1 := by
    rw [phase_free_norm hx hu]
    exact (wave_decay hu (arc_norm hx.le t)).2
  rw [framePower,norm_mul,norm_mul,frame_clock_norm,mul_one,norm_pow,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hw)

theorem SaddlePoint.mark_bound (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2) (he : 1/4 ≤ Density.share c.p x z)
    (hh : PhysicalPair c.p x z t (phaseNative c.p x z t A) (phaseNative c.p x z t B))
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    ‖h.atAngle d w m t‖ ≤ branchCost c+‖A‖^(slotsAt c-1)*markCeiling c z x t := by
  have ha := h.branch_retain hr ht he hh d w m
  have hb := h.mark_ceiling hr ht hh d m w
  have hf := norm_sub_norm_le (h.atAngle d w m t) (frameRead w m d c z x t A B)
  apply (sub_le_iff_le_add.mp (hf.trans ha)).trans
  rw [frameRead,norm_mul]
  exact add_le_add le_rfl (mul_le_mul (frame_norm h.center.1.1 h.center.1.2 _ _ _ _) hb
    (norm_nonneg _) (by positivity))

theorem SaddlePoint.mark_tail (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2) (he : 1/4 ≤ Density.share c.p x z) (hu : 10 ≤ |waveSD c z x*t|)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    (‖h.atAngle d w m t‖-branchCost c)*(waveSD c z x*t/10)^46 ≤
      5/10^14*markCeiling c z x t := by
  obtain ⟨A,B,hh⟩ := phase_roots c.p x (Density.share c.p x z) t
  have hg (U V : ℂ) (ho : PhysicalPair c.p x z t
      (phaseNative c.p x z t U) (phaseNative c.p x z t V))
      (hp : ‖U‖^(slotsAt c-1)*(waveSD c z x*t/10)^46 ≤ 5/10^14) :
      (‖h.atAngle d w m t‖-branchCost c)*(waveSD c z x*t/10)^46 ≤
        5/10^14*markCeiling c z x t := by
    have hm : 0 ≤ markCeiling c z x t := by
      have hs := mark_size_pos c z x t
      unfold markCeiling
      positivity
    linarith only [mul_le_mul_of_nonneg_left hp hm,
      mul_le_mul_of_nonneg_right (h.mark_bound hr ht he ho d m w)
        (by positivity : 0 ≤ (waveSD c z x*t/10)^46)]
  obtain ⟨ha,hb⟩ := h.root_tail hr.2.1 ht hu hh
  exact (hh.by_modulus (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight).elim
    (fun h' => hg A B h' ha) (fun h' => hg B A h' hb)

end Patterns.Weighted.AxisFlow
