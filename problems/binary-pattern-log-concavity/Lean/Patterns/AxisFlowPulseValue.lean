import Patterns.AxisFlowPulseFactor

/-!
# Exact normalized integrand at every angle

No choice of a square root occurs in the normalized
polynomial. The identity is valid on the full circle,
also at angles where the two complex roots coincide.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

def pulseWave (c : Center) (z x b t : ℝ) :=
  (↑(pulseGain c.p x z/frameEdge c z x):ℂ)*phaseFree x t^frameExtra c*
    frameClock c.p x z t*pulseTile c z x b t

theorem SaddleAt.pulse_value (h : SaddleAt c z x) (hz : 0 < z) (b t : ℝ) :
    testWave c z (Density.base c.p z x) b (arcPoint x t)*arcPhase c.n t =
      (pulseMass c z x:ℂ)*pulseWave c z x b t := by
  obtain ⟨hx,hu⟩ := h.1
  have hp : 0 < c.p := c.hp
  have ho := c.hk.trans (slot_range c).2.1
  rw [pulse_source c z b (Density.base_pos hp hx hu hz) (pulse_step hp hx hu hz t),
    mul_right_comm,
    mul_assoc _ (arcFree _ _ _) (arcPhase _ _),h.pulse_free,Nat.sub_add_cancel ho,
    pulseWave,pulse_tile c hx hu hz]
  rw [← mul_assoc (pulseMass c z x:ℂ),← mul_assoc (pulseMass c z x:ℂ),
    ← mul_assoc (pulseMass c z x:ℂ),pulse_front c hx hu hz]
  linear_combination -(Density.base c.p z x:ℂ)*arcFree (orderAt c-1) (offset c) (x:ℂ)*
    pulsePoly (slotsAt c-1) (slotsAt c) b
      (phaseScale c.p x z t*phaseUnit (speed c.p z x*t))
      (arcStep c.p (arcPoint x t)) (z*arcPoint x t^c.p) (boundary c)*
        pulse_factor c hx hu hz t

end Patterns.Weighted.AxisFlow
