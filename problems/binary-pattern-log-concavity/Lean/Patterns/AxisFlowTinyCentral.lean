import Patterns.AxisFlowTinyResidual

/-!
# Positive model minus an integrable error

The real-part estimate now covers the original
integrand, including the second root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactScan.tiny_central (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 0 ≤ u) (hl : u ≤ 8) :
    Density.profile c.p x z*(u^2*bellModel u-tinyError u) ≤ pulseRead c z x (1+1/10^12) u := by
  have hv : |u| ≤ 100 := by rw [abs_of_nonneg hu]; linarith only [hl]
  obtain ⟨A,B,hq,_,ha,hd,he⟩ := h.data.pair hv
  have hm := tiny_re (h.tiny_leading hx hu hl hq ha hd)
  have hr := h.tiny_residual hx hu (by linarith only [hl]) hq
  have hs := (abs_le.mp ((Complex.abs_re_le_norm _).trans hr)).1
  rw [he]
  linarith only [hm,hs,h.height]

theorem tiny_mid (hu : 8 ≤ u) (hl : u ≤ 16) :
    (8*u^2+4)*Real.exp (-(u^2/4)) ≤ 9/10000 := by
  have hv : 0 ≤ u := by linarith only [hu]
  have ha := pow_le_pow_left₀ hv hl 2
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hu 2
  have hh := circle_exp 16 (v:=u^2/4) (by push_cast; linarith only [hb])
  have hn : 8*u^2+4 ≤ 2052 := by linarith only [ha]
  exact (mul_le_mul hn hh (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem CompactScan.tiny_mid (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 8 ≤ u) (hl : u ≤ 16) :
    -(Density.profile c.p x z/1000) ≤ pulseRead c z x (1+1/10^12) u := by
  have hn : 0 ≤ u := by linarith only [hu]
  have hv : |u| ≤ 100 := by rw [abs_of_nonneg hn]; linarith only [hl]
  obtain ⟨A,B,hq,_,_,hd,he⟩ := h.data.pair hv
  obtain ⟨h₁,h₂⟩ := h.center.1
  have hw := wave_decay h₂ (arc_norm h₁.le (u/waveSD c z x))
  have ha := (hq.cut (show 0 < c.p from c.hp) h₁ h₂ h.data.weight).1.trans hw.2
  have hh := h.tiny_outer hx hn hl hq
  have hc := (h.data.central_scale hn (by linarith only [hl])).2.2.1
  have hm := h.leading_bound hh hd ha (by rw [h.data.standard]; linarith only [hc]) hq
  rw [mul_div_cancel₀ _ (h.center.pulse_sd h.data.weight).ne'] at hm
  have hr := h.tiny_residual hx hn hl hq
  rw [he]
  linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans hr)).1,
    (abs_le.mp ((Complex.abs_re_le_norm _).trans hm)).1,
    mul_le_mul_of_nonneg_left (AxisFlow.tiny_mid hu hl) (zero_le_one.trans h.height)]

end Patterns.Weighted.AxisFlow
