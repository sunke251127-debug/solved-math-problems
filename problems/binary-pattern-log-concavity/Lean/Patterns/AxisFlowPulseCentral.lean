import Patterns.AxisFlowPulseData

/-!
# Root separation on the first hundred standard deviations

The chosen interval lies inside every remaining
semicircle. Its width in phase variance is at most
one part in a hundred trillion.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

theorem PulseData.standard (h : PulseData c z x b) (u : ℝ) :
    (u/waveSD c z x)^2*Density.spread c.p x (Density.share c.p x z) =
      u^2/(slotsAt c:ℝ) := by
  have hh := h.center.pulse_sd h.weight
  have ht := slots_pos c
  rw [div_pow,div_mul_eq_mul_div,div_eq_div_iff (by positivity) ht.ne',
    h.center.total_spread h.weight]
  ring

theorem PulseData.pair (h : PulseData c z x b) (hu : |u| ≤ 100) :
    ∃ A B, PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B ∧ A ≠ B ∧
      ‖A-1‖ ≤ 2*(u^2/(slotsAt c:ℝ))/3 ∧ pulseGain c.p x z/2 ≤ ‖A-B‖ ∧
      pulseRead c z x (b+1/10^12) u =
        (pulseBranch c z x (b+1/10^12) (u/waveSD c z x) A B).re+
          (pulseBranch c z x (b+1/10^12) (u/waveSD c z x) B A).re := by
  have ht := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at ht
  have hm : u^2/(slotsAt c:ℝ) ≤ 1/10^14 := by
    rw [div_le_iff₀ (slots_pos c)]
    linarith only [ht,h.size]
  obtain ⟨A,B,hp,hn,ha,hd,he⟩ := pulse_near c h.center.1.1 h.center.1.2 h.weight
    (t:=u/waveSD c z x) (by rw [h.standard]; exact hm.trans (by norm_num))
  rw [h.standard] at ha
  exact ⟨A,B,hp,hn,ha,hd,by rw [pulseRead,he,Complex.add_re]⟩

end Patterns.Weighted.AxisFlow
