import Patterns.AxisFlowCentralMarks

/-!
# Damping of the central amplitudes

The common power contributes the Gaussian weight.
The normalized boundary error gains another factor
of the relative step.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

variable {h : SaddlePoint c z x}

def centralEdge (c : Center) (z x t : ℝ) (A B : ℂ) :=
  let U := phaseNative c.p x z t A
  let V := phaseNative c.p x z t B
  framePower c x z t A*(centralNoise c z x t U V/((U-V)*(frameEdge c z x:ℂ)))

theorem BellWindow.frame_damped (b : BellWindow h t A B) :
    ‖framePower c x z t A‖ ≤ bellWeight (waveSD c z x*t) := by
  rw [framePower,norm_mul,norm_mul,frame_clock_norm,mul_one,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) b.free.1)).trans b.damped

theorem BellWindow.edge (b : BellWindow h t A B) (hk : 1000000000000000000 ≤ c.k) :
    ‖centralEdge c z x t A B‖ ≤ 32*((c.p:ℝ)*t)*bellWeight (waveSD c z x*t) := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hp : 0 < c.p := c.hp
  have hs := h.edge_control (b.physical.separated hp hx hu h.weight b.sector)
  have hr := wave_root_pos hp hx hu h.weight
  have hn := (show 0 < Density.root c.p z x+boundary c by positivity).trans_le hs
  have ht := b.band
  have hw := (bell_weight (waveSD c z x*t)).1.trans_le (bell_weight _).2
  simp only [centralEdge]
  rw [norm_mul,norm_div,mul_comm (32*((c.p:ℝ)*t))]
  apply mul_le_mul b.frame_damped _ (by positivity) hw.le
  rw [div_le_iff₀ (by linarith only [hn])]
  linarith only [b.noise hk b.physical,mul_le_mul_of_nonneg_left hs ht]

theorem BellWindow.lead_norm (b : BellWindow h t A B) :
    ‖bellLead c z x t A B‖ ≤ 2*bellWeight (waveSD c z x*t) := by
  have hh : 0 ≤ bellHeight (Density.share c.p x z) := by linarith only [h.height_range.1]
  have hf := norm_sub_norm_le (bellFactor c z x t A B)
    (bellHeight (Density.share c.p x z):ℂ)
  rw [Complex.norm_of_nonneg hh] at hf
  rw [bellLead,norm_mul,mul_comm (2:ℝ)]
  exact mul_le_mul b.damped (by linarith only [hf,h.height_range.2,b.factor,b.narrow])
    (norm_nonneg _) ((bell_weight _).1.trans_le (bell_weight _).2).le

end Patterns.Weighted.AxisFlow
