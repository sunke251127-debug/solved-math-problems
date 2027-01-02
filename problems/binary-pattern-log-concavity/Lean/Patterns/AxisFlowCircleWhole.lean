import Patterns.AxisFlowCircleLeading

/-!
# A bound on the whole tiny circle

Keep the two errors separate. The first decreases
with the integration variable. The second can be
integrated as a constant over the entire diameter.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactScan.tiny_wave (h : CompactScan c z x) (hu : x ≤ 1/1000000000)
    (ht : |t| ≤ π) :
    ‖pulseWave c z x (1+1/10^12) t‖ ≤ Density.profile c.p x z*
      (circleTail (waveSD c z x*t)+circleOther (waveSD c z x)) := by
  have hp : 0 < c.p := c.hp
  obtain ⟨hx,hy⟩ := h.center.1
  have hz := h.data.weight
  have hg := zero_lt_one.trans (pulse_gain hp hx hy hz).1
  have hs := (angle_spread_share hp h.small hx hu h.lower h.upper.le).2
  have hv : t^2*Density.spread c.p x (Density.share c.p x z) ≤ 3/8 :=
    (mul_le_mul (angle_pi ht) hs (hx.le.trans (spread_radius hp hx hy hz))
      (by norm_num)).trans (by norm_num)
  obtain ⟨A,B,hq⟩ := phase_roots c.p x (Density.share c.p x z) t
  obtain ⟨ha,hb,hd⟩ := h.powers hu ht hq
  have hn := sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hg).trans_le hd))
  obtain ⟨h₁,h₂⟩ := hq.cut hp hx hy hz
  have hw : waveCut x t ≤ 1 := (wave_decay hy (arc_norm hx.le t)).2
  have hl := h.leading_bound ha hd (h₁.trans hw) hv hq
  rw [norm_sub_rev] at hd
  have hr := h.data.branch_rough hb hd (h₂.trans hw) t
  rw [hq.pulse hn]
  apply (norm_add_le _ _).trans
  unfold circleTail circleOther
  linarith only [hl,hr,mul_le_mul_of_nonneg_right h.data.absorb
    (Real.exp_pos (-(waveSD c z x^2/10))).le]

theorem CompactScan.tiny_read (h : CompactScan c z x) (hu : x ≤ 1/1000000000)
    (hl : 0 ≤ u) (ht : u ≤ pulseEnd c z x) :
    |pulseRead c z x (1+1/10^12) u| ≤
      Density.profile c.p x z*(circleTail u+circleOther (waveSD c z x)) := by
  have hw := h.center.pulse_sd h.data.weight
  have hh : |u/waveSD c z x| ≤ π := by
    rw [abs_of_nonneg (div_nonneg hl hw.le),div_le_iff₀ hw,mul_comm π]
    exact ht
  have hm := h.tiny_wave hu hh
  rw [mul_div_cancel₀ _ hw.ne'] at hm
  exact (Complex.abs_re_le_norm _).trans hm

end Patterns.Weighted.AxisFlow
