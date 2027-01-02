import Patterns.AxisFlowBroadAmplitude

/-!
# The power times its amplitude

Use the same Gaussian majorant after multiplication.
All constants in this estimate are independent of the
height and of the weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def broadEnvelope (c : Center) (z x t : ℝ) (A B : ℂ) :=
  A^(slotsAt c-1)*tinyAmp c z x t A B

theorem BroadWindow.envelope (h : BroadWindow c z x b m) (hu : 0 ≤ u)
    (hl : (m:ℝ)*(u/waveSD c z x) ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    let d := (m:ℝ)*(u/waveSD c z x)
    let E := broadEnvelope c z x (u/waveSD c z x) A B-(bellModel u:ℂ)
    ‖E‖ ≤ (8+3*u^2)*d*bellWeight u ∧
      |E.re| ≤ (40+31*u^2+5*u^4)*d^2*bellWeight u := by
  have ht := div_nonneg hu (h.data.center.pulse_sd h.data.weight).le
  obtain ⟨ha,hb⟩ := h.power hu hl hq
  obtain ⟨hg,hw⟩ := bell_weight u
  exact broad_envelope (mul_nonneg (Nat.cast_nonneg m) ht) (hg.le.trans hw)
    (h.power_decay hu hl hq) ha hb (h.amplitude ht hl hq) hg.le hw

theorem BroadWindow.central_angle (h : BroadWindow c z x b m) (hu : 0 ≤ u) (hl : u ≤ 10) :
    (m:ℝ)*(u/waveSD c z x) ≤ 1/20 := by
  rw [show (m:ℝ)*(u/waveSD c z x) = broadRatio c z x m*u by unfold broadRatio; ring]
  linarith only [mul_le_mul_of_nonneg_right h.ratio_upper hu,hl]

end Patterns.Weighted.AxisFlow
