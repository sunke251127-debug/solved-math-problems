import Patterns.AxisFlowPulseSplit

/-!
# The two branch contributions at a separated pair

The contribution of each branch is written with its
own signed denominator. On the branch near one the
amplitude approaches one at the origin.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

def pulseBoundary (c : Center) (z x t : ℝ) :=
  (boundary c:ℂ)*phaseScale c.p x z t

def pulseAmp (c : Center) (z x t : ℝ) (A B : ℂ) :=
  (pulseGain c.p x z:ℂ)/(A-B)*((A+pulseBoundary c z x t)/(frameEdge c z x:ℂ))*
    phaseFree x t^frameExtra c*frameClock c.p x z t

def pulseBranch (c : Center) (z x b t : ℝ) (A B : ℂ) :=
  A^(slotsAt c-1)*pulseAmp c z x t A B*
    pulseChange (slotsAt c) b (A*phaseUnit (speed c.p z x*t))

theorem PhasePair.pulse (h : PhasePair c.p x (Density.share c.p x z) t A B)
    (hn : A ≠ B) (b : ℝ) :
    pulseWave c z x b t = pulseBranch c z x b t A B+pulseBranch c z x b t B A := by
  dsimp only [pulseWave,pulseTile]
  rw [pulse_both h.lin h.const hn]
  simp only [pulseBranch,pulseAmp,pulseBoundary,pulseTerm,Complex.ofReal_div,
    div_eq_mul_inv]
  ring

theorem pulse_near (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (ht : t^2*Density.spread c.p x (Density.share c.p x z) ≤ 3/8) :
    ∃ A B, PhasePair c.p x (Density.share c.p x z) t A B ∧ A ≠ B ∧
      ‖A-1‖ ≤ 2*(t^2*Density.spread c.p x (Density.share c.p x z))/3 ∧
      pulseGain c.p x z/2 ≤ ‖A-B‖ ∧ ∀ b : ℝ,
      pulseWave c z x b t = pulseBranch c z x b t A B+pulseBranch c z x b t B A := by
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  have hg := (wave_ratio_range he hf).1
  obtain ⟨A,B,h⟩ := phase_roots c.p x (Density.share c.p x z) t
  obtain ⟨ha,_,hd⟩ := h.distance hp hx hu he hf (by linarith only [ht,hg])
  have hn : A ≠ B := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hd))
  exact ⟨A,B,h,hn,ha,hd,h.pulse hn⟩

end Patterns.Weighted.AxisFlow
