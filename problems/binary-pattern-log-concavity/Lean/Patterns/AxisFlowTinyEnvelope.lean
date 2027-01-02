import Patterns.AxisFlowTinyAmp

/-!
# The amplitude bound inside the central interval

Keep the norm estimate and the estimate about one.
They enter different terms of the final error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactScan.tiny_envelope (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 0 ≤ u) (hl : u ≤ 8)
    (hh : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B)
    (ha : ‖A-1‖ ≤ 2*(u^2/(slotsAt c:ℝ))/3) (hd : pulseGain c.p x z/2 ≤ ‖A-B‖) :
    let M := tinyAmp c z x (u/waveSD c z x) A B
    ‖M‖ ≤ 101/100 ∧ ‖M-1‖ ≤ 201/100*(u/waveSD c z x)+1/10000 := by
  obtain ⟨ht,_,hv,_⟩ := h.data.central_scale hu (by linarith only [hl])
  obtain ⟨h₁,h₂⟩ := h.center.1
  have hp : 0 < c.p := c.hp
  have hz := h.data.weight
  obtain ⟨he,hf⟩ := Density.share_bounds hp h₁ h₂ hz
  have hb := hh.tiny_other hp h₁ h₂ he hf (by rw [h.data.standard]; exact hv)
  have hn : ‖A-1‖ ≤ 1/1000000 := by linarith only [ha,hv]
  have hr := tiny_ratio (wave_ratio_range he hf).1.le hn hb hd
  have hw := wave_decay h₂ (arc_norm h₁.le (u/waveSD c z x))
  have hm := ((hh.cut hp h₁ h₂ hz).1).trans hw.2
  refine tiny_amp_product ht hr (h.tiny_mix hx ht hn) ?_
  rw [tinyMix,norm_mul,norm_pow,phase_free_norm h₁ h₂]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hw.1.le hw.2)).trans
    (circle_boundary c h₁ h₂ hz _ hm)

end Patterns.Weighted.AxisFlow
