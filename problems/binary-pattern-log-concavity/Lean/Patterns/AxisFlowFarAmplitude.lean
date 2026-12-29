import Patterns.AxisFlowFarGaussian

/-!
# Amplitude and signed change for the secondary branch

Interchanging the roots does not change the norm
of their separation. Use the near-unit estimate
on the inverse gap and the unit boundary bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.second_amp (h : FarShort P K c z x b) (ht : 0 ≤ t)
    (hl : 164*t ≤ 1/20) (hq : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖pulseAmp c z x t B A‖ ≤ 1+2*(164*t) := by
  obtain ⟨hx,hy⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  have hz := h.data.weight
  have hg := (pulse_gain hp hx hy hz).1.le
  have hm : (↑(164:ℕ):ℝ)*t ≤ 1/20 := by push_cast; exact hl
  have hd := mul_nonneg (Nat.cast_nonneg (α:=ℝ) 164) ht
  obtain ⟨ha,hb⟩ := h.band.other ht hm hq
  obtain ⟨hc,he⟩ := broad_gap hd hm (h.band.distance ht hm hq).2 ha hb
  have hr := (broad_inverse hg hd hm hc he).1
  push_cast at hr
  have hn : ‖(pulseGain c.p x z:ℂ)/(B-A)‖ ≤ 1+2*(164*t) := by
    have hw := norm_sub_norm_le ((pulseGain c.p x z:ℂ)/(A-B)) 1
    rw [norm_one] at hw
    rw [norm_div,norm_sub_rev B A,← norm_div]
    linarith only [hr,hw]
  have hv := wave_decay hy (arc_norm hx.le t)
  have hs := (hq.cut hp hx hy hz).2.trans hv.2
  rw [pulseAmp,norm_mul,frame_clock_norm,mul_one,norm_mul,norm_pow,phase_free_norm hx hy]
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hv.1.le hv.2))
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (circle_boundary c hx hy hz t hs)).trans hn

theorem far_change (hr : 1000000000000000000 ≤ R) (hd : -2 ≤ d) (hu : d ≤ 1)
    (hy : ‖Y‖ ≤ 1) :
    ‖pulseChange R (d+1/10^12) Y‖ ≤ 1001/1000*(4*R) := by
  have hp : 0 ≤ R := by linarith only [hr]
  have ht : |d+1/10^12| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hd,hu]
  have hb : ‖Y-1‖ ≤ 2 := by
    have hh := norm_sub_le Y 1
    rw [norm_one] at hh
    linarith only [hh,hy]
  unfold pulseChange
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_neg,norm_pow,norm_mul,Complex.norm_of_nonneg hp,Complex.norm_real,
    Real.norm_eq_abs]
  linarith only [hr,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hp,
    mul_le_mul ht hy (norm_nonneg _) (by norm_num)]

end Patterns.Weighted.AxisFlow
