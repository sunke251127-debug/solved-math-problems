import Patterns.AxisFlowOuterRead

/-!
# Reducing to the first ten units

Compare the single angular cutoff with ten
standardized units. If the angular cutoff is
smaller, move it out to ten by monotonicity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem OuterSmall.mono (hh : OuterSmall k y) (hx : 0 ≤ x) (hu : x ≤ y) :
    OuterSmall k x :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu (k-3))
    (by positivity : 0 ≤ 10^12*76*((k:ℝ)+3)^5)).trans hh

theorem SaddlePoint.outer_main (h : SaddlePoint c z x) (hr : h.range)
    (hk : 5000000 ≤ c.k) (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-h.prefixTrack d m w (2*waveSD c z x/c.p)| ≤ 3/10^12 := by
  obtain ⟨ha,hb⟩ := outer_angle hr.1
  rw [show 2*waveSD c z x/c.p = waveSD c z x*outerAngle c.p by rw [outerAngle]; ring]
  exact h.outer_read hr ha.le hb (h.outer_small hr hk) d m w

theorem SaddlePoint.outer_short (h : SaddlePoint c z x) (hr : h.range)
    (ht : 0 ≤ t) (hu : waveSD c z x*t ≤ 10) (hq : OuterSmall c.k (waveCut x t))
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-h.centralTrack d m w| ≤ 3/10^12 := by
  obtain ⟨hx,hx'⟩ := h.center.1
  have hh := h.sd_pos
  have hv : 0 < 10/waveSD c z x := by positivity
  have hl : 10/waveSD c z x ≤ π := by
    apply le_trans _ (min_le_left π (3*π*(1-x)/(8*Real.sqrt x)))
    rw [div_le_iff₀ hh,mul_comm]
    exact le_trans (by norm_num : (10:ℝ) ≤ 18) (h.track_lower (h.core_scope hr))
  have hm : t ≤ |10/waveSD c z x| := by
    rw [abs_of_pos hv,le_div_iff₀ hh,mul_comm]
    exact hu
  have hc := wave_cut hx hx' ht hm (by rw [abs_of_pos hv]; exact hl)
  have hs := hq.mono (wave_decay hx' (arc_norm hx.le (10/waveSD c z x))).1.le hc
  have he := h.outer_read hr hv.le hl hs d m w
  rw [mul_div_cancel₀ _ hh.ne'] at he
  exact he

end Patterns.Weighted.AxisFlow
