import Patterns.AxisFlowFarCost

/-!
# The positive root outside the central interval

Use H + 1 in the integrable majorant so that no
lower bound of one on the height is required.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_center (hr : 0 < R) (hh : 0 ≤ H) (hb : 0 ≤ b) (ht : b ≤ 2)
    (ha : ‖A‖ ≤ 1) (hd : ‖A-1‖ ≤ 1) (hl : R*‖A-1‖ ≤ u^2)
    (he : R*t^2=H*u^2) :
    ‖pulseChange R b (A*phaseUnit t)‖ ≤ (H+1)*(4*u^2+2) := by
  have hy : ‖A*phaseUnit t‖ ≤ 1 := by rwa [norm_mul,phase_norm_one,mul_one]
  have hm := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg (A-1)) hd) hr.le
  linarith only [circle_change hr.le hb ht hy,hm,hl,hh,he,
    mul_le_mul_of_nonneg_left (circle_displacement A t) hr.le,
    mul_nonneg hh (sq_nonneg u),sq_nonneg u]

theorem BroadWindow.leading (h : BroadWindow c z x b m) (hu : 0 ≤ u)
    (hl : (m:ℝ)*(u/waveSD c z x) ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B)
    (hd : pulseGain c.p x z/2 ≤ ‖A-B‖) :
    ‖pulseBranch c z x (b+1/10^12) (u/waveSD c z x) A B‖ ≤
      (Density.profile c.p x z+1)*broadTail u := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have ht := div_nonneg hu (h.data.center.pulse_sd h.data.weight).le
  have ha := (hq.cut (show 0 < c.p from c.hp) hx hh h.data.weight).1.trans
    (wave_decay hh (arc_norm hx.le _)).2
  have hn := (h.distance ht hl hq).1
  have hv := h.small_angle hl ht
  have hw : ‖A-1‖ ≤ 1 := by linarith only [hn,hv]
  rw [h.data.standard] at hn
  have hs : (slotsAt c:ℝ)*‖A-1‖ ≤ u^2 := by
    linarith only [mul_le_mul_of_nonneg_left hn (slots_pos c).le,
      mul_div_cancel₀ (u^2) (slots_pos c).ne',sq_nonneg u]
  have hp := h.power_decay hu hl hq
  apply (h.data.branch_bound hp hd ha (far_center (slots_pos c) h.height
    (by linarith only [h.data.floor]) (by linarith only [h.data.ceiling]) ha hw hs
    (h.data.profile_angle u))).trans_eq
  unfold broadTail
  ring

end Patterns.Weighted.AxisFlow
