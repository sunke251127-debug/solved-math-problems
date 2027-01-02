import Patterns.AxisFlowSlopeTailMode

/-!
# Tail amplitude for a retained branch

There is no additional power of the inverse width in
the estimate. The fixed budget at parameter four now
applies to each normalized reading.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem slope_budget (hu : 10 ≤ u) :
    2*(1+8*u)^2*slopeSize u ≤ trackBudget 4*(u/10)^4 := by
  have hh := track_polynomial (by norm_num : (0:ℝ) ≤ 4) (show 1 ≤ u/10 by linarith only [hu])
  rw [mul_div_cancel₀ _ (by norm_num : (10:ℝ) ≠ 0)] at hh
  apply le_trans _ hh
  unfold slopeSize
  exact le_of_eq (by ring)

theorem SaddlePoint.slope_frame (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (ht : (c.p:ℝ)*|t| ≤ 2)
    (hu : 10 ≤ waveSD c z x*t)
    (hh : PhysicalPair c.p x z t (phaseNative c.p x z t A) (phaseNative c.p x z t B))
    (hy : ‖A‖ ≤ 1) (hc : ‖A-1‖*‖B-1‖ ≤ (waveSD c z x*t)^2/(slotsAt c:ℝ))
    (o : ArcSide) (m : WaveMode) (w : WavePart) :
    ‖frameAmp w m o c z x t A B‖ ≤ trackBudget 4/m.normalizer c z x*(waveSD c z x*t/10)^4 := by
  obtain ⟨hx,hx'⟩ := h.center.1
  have hp : 0 < c.p := c.hp
  have hv : 0 ≤ waveSD c z x*t := by linarith only [hu]
  have hn := nonneg_of_mul_nonneg_right hv h.sd_pos
  have he := (h.thin_exclude hr hk).le
  have ha := focus_distance hc (hh.other_cut hp hx hx' h.weight ht he)
  have hg := h.adjacent_le hr hk hn ht ha
  have hw : ‖A*phaseUnit (speed c.p z x*t)‖ ≤ 1 := by rwa [norm_mul,phase_norm_one,mul_one]
  obtain ⟨hm,hj⟩ := h.slope_mode hr hk hn ht hh o m
  have hs := h.edge_control (hh.separated hp hx hx' h.weight ht)
  have hl := wave_root_pos hp hx hx' h.weight
  have hd := (show 0 < Density.root c.p z x+boundary c by positivity).trans_le hs
  have hf := (h.normalizer_le hr hk m).1
  have hb := zero_lt_one.trans_le (slope_size hv).2.2
  simp only [frameAmp]
  rw [norm_div,div_le_iff₀ (by linarith only [hd])]
  apply (mark_form w (saddle_scale_pos c).le hw hg hm hj).trans
  have h₁ := mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (1+8*(waveSD c z x*t))^2*(slopeSize (waveSD c z x*t)/m.normalizer c z x))
  have h₂ := div_le_div_of_nonneg_right (slope_budget hu) hf.le
  have h₃ := mul_le_mul_of_nonneg_right h₂ (nonneg_of_mul_nonneg_right hd.le (by norm_num))
  simp only [div_eq_mul_inv] at h₁ h₃ ⊢
  linarith only [h₁,h₃]

end Patterns.Weighted.AxisFlow
