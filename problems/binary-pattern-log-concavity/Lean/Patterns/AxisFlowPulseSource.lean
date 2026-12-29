import Patterns.AxisFlowPulsePoly

/-!
# Extracting the first free factor of the score test

The two steps from the left neighbor contribute
a single power and a square of the same complex
ratio. This keeps the cancellation inside the integral.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

theorem pulse_source (c : Center) (z b : ℝ) (ha : 0 < a) (hG : waveG X = (a:ℂ)*G) :
    testWave c z a b X = (a:ℂ)*arcFree (orderAt c-1) (offset c) X*
      pulsePoly (slotsAt c-1) (slotsAt c) b G
        (arcStep c.p X) (z*X^c.p) (boundary c) := by
  have hk := c.hk
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  have h₁ : c.k+degreeShift c=orderAt c-1+1 := by unfold orderAt; omega
  have h₂ : c.k+1+degreeShift c=orderAt c-1+1+1 := by unfold orderAt; omega
  have h₃ : c.k+rowShift c=slotsAt c-1+1 := by unfold slotsAt; omega
  have h₄ : c.k+1+rowShift c=slotsAt c-1+2 := by unfold slotsAt; omega
  rw [testWave,arcBlend,wave_words,wave_words,wave_words,
    show c.k-1+degreeShift c=orderAt c-1 by unfold orderAt; omega,
    show c.k-1+rowShift c=slotsAt c-1 by unfold slotsAt; omega,
    h₁,h₂,h₃,h₄,wave_free_next (orderAt c-1+1),wave_free_next (orderAt c-1),hG,pulsePoly]
  push_cast
  field_simp <;> ring

def pulseTile (c : Center) (z x b t : ℝ) :=
  let e := Density.share c.p x z
  pulsePoly (slotsAt c-1) (slotsAt c) b (phaseUnit (speed c.p z x*t))
    (phaseLinear c.p x e t) (phaseConstant c.p x e t)
    ((boundary c:ℂ)*phaseScale c.p x z t)

theorem pulse_tile (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (b t : ℝ) :
    pulseTile c z x b t = phaseScale c.p x z t^(slotsAt c-1)*
      pulsePoly (slotsAt c-1) (slotsAt c) b
        (phaseScale c.p x z t*phaseUnit (speed c.p z x*t))
        (arcStep c.p (arcPoint x t)) (z*arcPoint x t^c.p) (boundary c) := by
  have hp : 0 < c.p := c.hp
  dsimp only [pulseTile]
  rw [phase_linear_eq hp hx hu hz,phase_constant_eq hp hx hu hz,pulse_poly_scale]

end Patterns.Weighted.AxisFlow
