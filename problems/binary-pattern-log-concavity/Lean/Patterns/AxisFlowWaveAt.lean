import Patterns.AxisFlowWaveBody
import Patterns.AxisFlowWaveReal

/-!
# Cancellation at the positive radius for every orientation

The entire marked wave at the real point consists
of a boundary term times a power of the smaller
root. The exponent is the number of slots of the
chosen score, including its orientation shift.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem SaddlePoint.wave_center (h : SaddlePoint c z x) (d : ArcSide) (i : ℕ) :
    waveIntegrand d c z x i x =
      (waveEdge c z x:ℂ)*(waveSmall c.p z x:ℂ)^(i+rowShift c) := by
  obtain ⟨hs,hz⟩ := wave_real_pair c.p h.center.1.1 h.center.1.2 h.weight
  rw [waveIntegrand,waveBody,h.signal_zero,wave_j_zero (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2,
    zero_mul,zero_mul,zero_add,add_zero,wave_other hs hz]

theorem SaddlePoint.wave_residual (h : SaddlePoint c z x) (d : ArcSide) (i : ℕ) :
    (h.panel d).rateWave c z i x =
      arcFree (i+degreeShift c) (offset c) x*
        ((waveEdge c z x:ℂ)*(waveSmall c.p z x:ℂ)^(i+rowShift c)) := by
  rw [h.rate_wave,h.wave_center]

theorem SaddlePoint.no_boundary (h : SaddlePoint c z x) (hb : boundary c = 0)
    (d : ArcSide) (i : ℕ) : (h.panel d).rateWave c z i x = 0 := by
  rw [h.wave_residual]
  simp [waveEdge,hb]

theorem SaddlePoint.wave_value (h : SaddlePoint c z x) (i : ℕ) :
    (Density.gap c.p z x:ℂ)*arcWords c i z x = arcFree (i+degreeShift c) (offset c) x*
      (((Density.root c.p z x:ℂ)+boundary c)*(Density.root c.p z x:ℂ)^(i+rowShift c)-
        ((waveSmall c.p z x:ℂ)+boundary c)*(waveSmall c.p z x:ℂ)^(i+rowShift c)) := by
  obtain ⟨hs,hz⟩ := wave_real_pair c.p h.center.1.1 h.center.1.2 h.weight
  rw [wave_words,mul_left_comm,← wave_real_diff,wave_value_split hs hz]

end Patterns.Weighted.AxisFlow
