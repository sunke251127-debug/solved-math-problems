import Patterns.AxisFlowPulseBranch
import Patterns.AxisFlowTrackIntegral

/-!
# Continuity and real symmetry of the combined integrand

Return to the convergent row series to obtain both
properties without any global labeling of the two
complex roots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped ComplexConjugate

theorem SaddleAt.pulse_div (h : SaddleAt c z x) (hz : 0 < z) (b t : ℝ) :
    pulseWave c z x b t =
      testWave c z (Density.base c.p z x) b (arcPoint x t)*arcPhase c.n t/
        (pulseMass c z x:ℂ) := by
  rw [h.pulse_value hz,mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.mpr (pulse_positive c h.1.1 h.1.2 hz).ne')]

theorem SaddleAt.pulse_continuous (h : SaddleAt c z x) (hz : 0 < z) (b : ℝ) :
    Continuous (pulseWave c z x b) := by
  have hc : Continuous (fun t =>
      testWave c z (Density.base c.p z x) b (arcPoint x t)) := by
    exact (arc_blend (arc_words c (c.k-1) z) (arc_words c c.k z)
      (arc_words c (c.k+1) z) _ _ _).on_circle h.1.1 h.1.2
  rw [show pulseWave c z x b = fun t =>
    testWave c z (Density.base c.p z x) b (arcPoint x t)*arcPhase c.n t/
      (pulseMass c z x:ℂ) from funext (h.pulse_div hz b)]
  exact (hc.mul (show Continuous (arcPhase c.n) by unfold arcPhase; fun_prop)).div_const _

theorem SaddleAt.pulse_reflect (h : SaddleAt c z x) (hz : 0 < z) (b t : ℝ) :
    conj (pulseWave c z x b t) = pulseWave c z x b (-t) := by
  have hc : conj (testWave c z (Density.base c.p z x) b (arcPoint x t)) =
      testWave c z (Density.base c.p z x) b (arcPoint x (-t)) :=
    (arc_blend (arc_words c (c.k-1) z) (arc_words c c.k z)
      (arc_words c (c.k+1) z) _ _ _).reflect h.1.1 h.1.2 t
  rw [h.pulse_div hz,h.pulse_div hz,map_div₀,map_mul,hc,track_phase,Complex.conj_ofReal]

theorem SaddleAt.pulse_sd (h : SaddleAt c z x) (hz : 0 < z) : 0 < waveSD c z x := by
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp h.1.1 h.1.2 hz
  exact mul_pos (saddle_scale_pos c) (Real.sqrt_pos.mpr
    (Density.spread_pos hp h.1.1 h.1.2 he hf))

end Patterns.Weighted.AxisFlow
