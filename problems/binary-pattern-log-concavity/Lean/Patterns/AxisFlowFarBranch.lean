import Patterns.AxisFlowFarAmplitude

/-!
# Combining the three factors of the secondary branch

Bound the signed change directly, including
negative comparison levels. The normalized
odd loss enters only through the prefactor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.second_branch (h : FarShort P K c z x b)
    (ht : 0 ≤ t) (hl : 164*t ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) t A B)
    (hg : 0 ≤ g) (ha : 1+2*(164*t) ≤ a)
    (hv : ‖B^(slotsAt c-1)‖ ≤ farDamp c z x*(1001/1000*g)) :
    ‖pulseBranch c z x (farLevel P K z+1/10^12) t B A‖ ≤
      (farLoad P K z+8/25)*((1001/1000)^2*a*g) := by
  obtain ⟨hx,hy⟩ := h.data.center.1
  have hs := (hq.cut (show 0 < c.p from c.hp) hx hy h.data.weight).2.trans
    (wave_decay hy (arc_norm hx.le t)).2
  have hh : ‖B*phaseUnit (speed c.p z x*t)‖ ≤ 1 := by
    rwa [norm_mul,phase_norm_one,mul_one]
  have hc := far_change h.data.size h.level.1 h.level.2.1 hh
  have hb := (h.second_amp ht hl hq).trans ha
  have hp : 0 ≤ a := (norm_nonneg _).trans hb
  have hn := mul_le_mul hv hb (norm_nonneg _) ((norm_nonneg _).trans hv)
  have hd : 4*(slotsAt c:ℝ)*farDamp c z x ≤ farLoad P K z+8/25 := h.prefactor h.short
  rw [pulseBranch,norm_mul,norm_mul]
  apply (mul_le_mul hn hc (norm_nonneg _) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hn)).trans
  linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hp hg)]

theorem FarShort.second_center (h : FarShort P K c z x b)
    (hu : 0 ≤ u) (hl : u ≤ 10)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    ‖pulseBranch c z x (farLevel P K z+1/10^12) (u/waveSD c z x) B A‖ ≤
      (farLoad P K z+17/50)*bellModel u := by
  have hd := h.central_scale hu hl
  have ht := div_nonneg hu (h.data.center.pulse_sd h.data.weight).le
  have hg := (bell_weight u).1.le
  apply (h.second_branch ht (hd.trans (by norm_num)) hq hg
    (show 1+2*(164*(u/waveSD c z x)) ≤ 1001/1000 by linarith only [hd])
    (h.central_power hu hl hq)).trans
  linarith only [mul_le_mul_of_nonneg_right h.load_data.2.1 hg,hg]

theorem FarShort.second_inner (h : FarShort P K c z x b)
    (hu : 0 ≤ u) (hl : 164*(u/waveSD c z x) ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    ‖pulseBranch c z x (farLevel P K z+1/10^12) (u/waveSD c z x) B A‖ ≤
      4*bellWeight u := by
  have ht := div_nonneg hu (h.data.center.pulse_sd h.data.weight).le
  have hg : 0 ≤ bellWeight u := (Real.exp_pos _).le
  apply (h.second_branch ht hl hq hg
    (show 1+2*(164*(u/waveSD c z x)) ≤ 11/10 by linarith only [hl])
    (h.inner_power hu hl hq)).trans
  linarith only [mul_le_mul_of_nonneg_right h.load_data.2.1 hg,hg]

end Patterns.Weighted.AxisFlow
