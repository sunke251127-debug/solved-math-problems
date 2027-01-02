import Patterns.AxisFlowTinyLeading

/-!
# The secondary contribution in both central windows

The suppression of the second root is uniform in u.
Use the same bound up to standardized distance sixteen.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_other_small (hv : 34 < v) : circleOther v ≤ 1/10000 := by
  have hp : 0 ≤ v := by linarith only [hv]
  have hh : 1 ≤ v*π := by linarith only [hv,mul_le_mul_of_nonneg_left Real.pi_gt_three.le hp]
  have hn : 0 ≤ circleOther v := by unfold circleOther; positivity
  linarith only [circle_other_total hv,mul_le_mul_of_nonneg_right hh hn]

theorem CompactScan.tiny_residual (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 0 ≤ u) (hl : u ≤ 16)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    ‖pulseBranch c z x (1+1/10^12) (u/waveSD c z x) B A‖ ≤
      Density.profile c.p x z/10000 := by
  obtain ⟨h₁,h₂⟩ := h.center.1
  have hw := wave_decay h₂ (arc_norm h₁.le (u/waveSD c z x))
  have hn := (hq.cut (show 0 < c.p from c.hp) h₁ h₂ h.data.weight).2.trans hw.2
  obtain ⟨ht,hs,_,_⟩ := h.data.central_scale hu (by linarith only [hl])
  have hm : |u/waveSD c z x| ≤ π := by
    rw [abs_of_nonneg ht]
    linarith only [hs,hl,Real.pi_gt_three]
  obtain ⟨_,hb,hd⟩ := h.powers hx hm hq
  rw [norm_sub_rev] at hd
  have hr := h.data.branch_rough hb hd hn (u/waveSD c z x)
  have hc := mul_le_mul_of_nonneg_left (tiny_other_small h.data.deviation)
    (zero_le_one.trans h.height)
  unfold circleOther at hc
  linarith only [hr,hc,mul_le_mul_of_nonneg_right h.data.absorb
    (Real.exp_pos (-(waveSD c z x^2/10))).le]

theorem tiny_re (h : ‖X-↑a‖ ≤ b) : a-b ≤ X.re := by
  rw [norm_sub_rev] at h
  have he := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re,Complex.ofReal_re] at he
  linarith only [he]

end Patterns.Weighted.AxisFlow
