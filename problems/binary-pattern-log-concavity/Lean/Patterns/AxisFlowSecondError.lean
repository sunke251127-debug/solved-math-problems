import Patterns.AxisFlowSecondContribution
import Patterns.AxisFlowSecondCut

/-!
# A uniform pointwise bound for the omitted root

In the moving frame the smaller contribution
has a factor of four fifths at least once for
each slot except two. The estimate already
includes the slope and the curvature markings.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

theorem SaddlePoint.second_small (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (m : WaveMode) (w : WavePart) (hn : ‖X‖ = x)
    (ha : ‖A‖ ≤ Density.root c.p z x) (hd : Density.root c.p z x/2 ≤ ‖D‖)
    (hm : waveDecay x X*‖A‖ ≤ 4/5*Density.root c.p z x) :
    ‖w.contribution m d c z x X D A‖ ≤ waveMass c z x c.k/10^16*‖D‖ := by
  have hh := h.second_part hr d m w hn ha hd (by norm_num) (by norm_num) hm
  have hp := wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hv := h.mass_pos c.k
  obtain ⟨_,hs,ht⟩ := slot_range c
  have hl : (slotsAt c:ℝ)+1 ≤ (c.k:ℝ)+3 := by exact_mod_cast (by omega : slotsAt c+1 ≤ c.k+3)
  have he := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ secondBound c z x (4/5)*waveMass c z x c.k by unfold secondBound; positivity)
  unfold secondBound at hh he
  linarith only [hh,he,mul_le_mul_of_nonneg_right hd hv.le,
    mul_le_mul_of_nonneg_right (second_fall hr.2.1) (mul_pos hp hv).le]

theorem phase_attenuation (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (t : ℝ) (A : ℂ) :
    waveDecay x (arcPoint x t)*‖phaseNative p x z t A‖ = ‖A‖*Density.root p z x := by
  have ht : 0 < waveCut x t := (wave_decay hu (arc_norm hx.le t)).1
  have hr := wave_root_pos hp hx hu hz
  change waveCut x t*_ = _
  rw [phaseNative,norm_div,phase_scale_norm hp hx hu hz]
  field_simp <;> ring

theorem SaddlePoint.companion_bound (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (m : WaveMode) (w : WavePart) (he : 1/4 ≤ Density.share c.p x z)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    let U := phaseNative c.p x z t A
    let V := phaseNative c.p x z t B
    ‖w.contribution m d c z x (arcPoint x t) (V-U) V‖ ≤
      waveMass c z x c.k/10^16*‖V-U‖ := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hn := arc_norm hx.le t
  have hb := wave_budget (show 0 < c.p from c.hp) hx hu h.weight hn
  obtain ⟨hs,hz⟩ := hh.physical (show 0 < c.p from c.hp) hx hu h.weight
  rw [add_comm] at hs
  rw [mul_comm (A/_)] at hz
  dsimp only
  have ha : ‖phaseNative c.p x z t B‖ ≤ Density.root c.p z x := hb.root_bound hs hz
  apply h.second_small hr d m w hn ha
  · rw [norm_sub_rev]
    exact h.separated hr.2.1 ht hh
  rw [phase_attenuation (show 0 < c.p from c.hp) hx hu h.weight]
  exact mul_le_mul_of_nonneg_right (h.companion hr.2.1 he ht hh) hb.pos.le

end Patterns.Weighted.AxisFlow
