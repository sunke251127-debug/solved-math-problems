import Patterns.AxisFlowBroadDecay

/-!
# The outer arc for all remaining compact radii

Once the scaled angle is at least 1/20, the geometric
factor alone provides the uniform exponential bound.
This avoids dividing by the distance between the roots
on the outer arc.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactBand.outside_cut (h : CompactBand c z x m)
    (ht : |t| ≤ π) (hl : 1/20 ≤ (m:ℝ)*t) :
    waveCut x t ≤ 1-1/7000000000000000 := by
  have hx := h.scan.center.1.1
  have hu := h.scan.center.1.2
  have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/20) hl 2
  have hd : 1/1200000000000000 ≤ phaseVar x*t^2 := by
    linarith only [hm,mul_le_mul_of_nonneg_right h.variance (sq_nonneg t)]
  exact (angle_geo hx hu ht (by norm_num) (by norm_num) hd).trans (by norm_num)

theorem CompactBand.outside (h : CompactBand c z x m) (ht : |t| ≤ π)
    (hl : 1/20 ≤ (m:ℝ)*t) : ‖pulseWave c z x (1+1/10^12) t‖ ≤ broadWaste c := by
  have hv := wave_decay h.scan.center.1.2 (arc_norm h.scan.center.1.1.le t)
  have hk := h.scan.large.trans (slot_range c).1
  have hr : 13 ≤ slotsAt c := by omega
  have he := (frame_extra c).2.1
  have hp := pow_le_pow_of_le_one hv.1.le hv.2
    (show slotsAt c-1 ≤ orderAt c by omega)
  have hh := hp.trans (broad_exponent hr hv.1.le (h.outside_cut ht hl))
  apply (h.scan.data.bound t).trans
  unfold broadWaste
  exact mul_le_mul (by linarith only [slots_pos c]) hh (pow_nonneg hv.1.le _) (by positivity)

theorem CompactBand.outside_read (h : CompactBand c z x m)
    (hu : 0 ≤ u) (hh : u ≤ pulseEnd c z x) (hl : 1/20 ≤ (m:ℝ)*(u/waveSD c z x)) :
    |pulseRead c z x (1+1/10^12) u| ≤ broadWaste c := by
  have hw := h.scan.center.pulse_sd h.scan.data.weight
  have ht : |u/waveSD c z x| ≤ π := by
    rw [abs_of_nonneg (div_nonneg hu hw.le),div_le_iff₀ hw,mul_comm π]
    exact hh
  exact (Complex.abs_re_le_norm _).trans (h.outside ht hl)

end Patterns.Weighted.AxisFlow
