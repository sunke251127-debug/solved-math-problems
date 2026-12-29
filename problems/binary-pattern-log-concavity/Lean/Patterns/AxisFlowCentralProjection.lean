import Patterns.AxisFlowCentralArea

/-!
# Returning to the real track

On the central interval the second root has an
absolute error bound. Projection to the real part
and multiplication by the mode normalizer cannot
increase that error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Filter MeasureTheory

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ} {f φ : ℝ → ℝ}

open scoped Real

theorem central_projection (ha : 0 ≤ a) (hb : a ≤ 1)
    (hd : ‖X-Y‖ ≤ 1/10^16) (he : ‖(a:ℂ)*Y-Z‖ ≤ v) :
    |a*X.re-Z.re| ≤ v+1/10^16 := by
  have hh := Complex.abs_re_le_norm ((a:ℂ)*X-Z)
  rw [Complex.sub_re,Complex.re_ofReal_mul] at hh
  apply hh.trans
  rw [show (a:ℂ)*X-Z=(a*Y-Z)+(a:ℂ)*(X-Y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul (a:ℂ) (X-Y),Complex.norm_of_nonneg ha]
  exact add_le_add he ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hd)

theorem BellWindow.real_error {h : SaddlePoint c z x} (b : BellWindow h t A B)
    (hk : 1000000000000000000 ≤ c.k) (i : WavePart) (m : WaveMode) (o : ArcSide) :
    let u := waveSD c z x*t
    |m.normalizer c z x*h.track o i m u-(centralModel i m o c z x u).re| ≤
      centralCost u*((c.p:ℝ)*t)*bellWeight u+1/10^16 := by
  dsimp only [SaddlePoint.track]
  rw [mul_div_cancel_left₀ _ h.sd_pos.ne']
  obtain ⟨ha,hb⟩ := h.normalizer_le b.range hk m
  exact central_projection ha.le hb
    (h.frame_error b.range (h.thin_exclude b.range hk).le b.absolute b.pair o i m)
    (b.uniform hk m o i)

theorem SaddlePoint.central_point_error (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (i : WavePart) (m : WaveMode) (o : ArcSide)
    (hu : 0 ≤ u) (hw : u ≤ 10) :
    |m.normalizer c z x*h.track o i m u-(centralModel i m o c z x u).re| ≤
      (c.p:ℝ)/waveSD c z x*centralMajor u+1/10^16 := by
  have hd := h.sd_pos
  have ht : 0 ≤ u/waveSD c z x := div_nonneg hu hd.le
  have ha : (c.p:ℝ)*(u/waveSD c z x) ≤ 1/100 := by
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    linarith only [mul_le_mul_of_nonneg_right (h.frequency hr hk).1 hu,hw]
  obtain ⟨A,B,hh⟩ := phase_roots c.p x (Density.share c.p x z) (u/waveSD c z x)
  have hb : BellWindow h (u/waveSD c z x) A B :=
    ⟨hr,ht,ha,by rwa [mul_div_cancel₀ _ hd.ne'],hh⟩
  have hf := hb.real_error hk i m o
  dsimp only at hf
  rw [mul_div_cancel₀ _ hd.ne'] at hf
  apply hf.trans_eq
  unfold centralMajor
  ring

end Patterns.Weighted.AxisFlow
