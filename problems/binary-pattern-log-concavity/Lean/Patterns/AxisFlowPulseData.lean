import Patterns.AxisFlowPulseGlobal
import Patterns.AxisFlowCompactTotal

/-!
# Common numerical bounds for the two families

The data record contains only the size and
density hypotheses used in estimating the integral.
It does not assume a sign for that integral.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

structure PulseData (c : Center) (z x b : ℝ) : Prop where
  small : c.p ≤ 54
  large : 1000000000000000000 ≤ c.k
  lower : 1 < z
  center : SaddleAt c z x
  floor : 0 ≤ b
  ceiling : b ≤ 1
  total : 1199 < waveSD c z x^2
  separation : b+3/5000000 < Density.profile c.p x z

theorem CompactScan.data (h : CompactScan c z x) : PulseData c z x 1 :=
  ⟨h.small,h.large,h.lower,h.center,zero_le_one,le_rfl,h.total,h.excess⟩

theorem PulseData.weight (h : PulseData c z x b) : 0 < z := zero_lt_one.trans h.lower

theorem PulseData.size (h : PulseData c z x b) : (1000000000000000000:ℝ) ≤ slotsAt c := by
  exact_mod_cast h.large.trans (slot_range c).1

theorem PulseData.deviation (h : PulseData c z x b) : 34 < waveSD c z x := by
  have ht := h.center.pulse_sd h.weight
  by_contra! hh
  linarith only [h.total,pow_le_pow_left₀ ht.le hh 2]

theorem PulseData.full (h : PulseData c z x b) : 100 < pulseEnd c z x := by
  rw [pulseEnd]
  linarith only [mul_lt_mul_of_pos_left Real.pi_gt_three (h.center.pulse_sd h.weight),
    h.deviation]

theorem PulseData.bound (h : PulseData c z x b) (t : ℝ) :
    ‖pulseWave c z x (b+1/10^12) t‖ ≤ 8*(slotsAt c:ℝ)*waveCut x t^orderAt c :=
  pulse_global c h.center.1.1 h.center.1.2 h.weight
    (by linarith only [h.floor]) (by linarith only [h.ceiling]) t

end Patterns.Weighted.AxisFlow
