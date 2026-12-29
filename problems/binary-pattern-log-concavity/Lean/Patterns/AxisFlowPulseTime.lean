import Patterns.AxisFlowFrameReading
import Patterns.AxisFlowTestContact

/-!
# The phase balance for any supported saddle

Only the equality of the mean and the usable length
is needed to remove the linear phase. In particular
no sign condition on the slope parameter is required.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

theorem SaddleAt.pulse_clock (h : SaddleAt c z x) (t : ℝ) :
    phaseUnit t^(offset c)*arcPhase c.n t =
      phaseUnit t*frameClock c.p x z t^(slotsAt c) := by
  have hh : (usable c:ℝ)+offset c = c.n := by exact_mod_cast frame_offset c
  rw [frameClock,phase_power,phase_power,frame_phase,← phase_join,← phase_join]
  congr 1
  linarith only [congrArg (fun a => a*t) h.balance,congrArg (fun a => a*t) hh]

theorem SaddleAt.pulse_free (h : SaddleAt c z x) (s : ℕ) (t : ℝ) :
    arcFree s (offset c) (arcPoint x t)*arcPhase c.n t =
      arcFree s (offset c) x*phaseFree x t^(s+1)*frameClock c.p x z t^(slotsAt c) := by
  apply mul_left_cancel₀ (frame_unit_ne t)
  rw [← mul_assoc,mul_comm (phaseUnit t),frame_free_ratio h.1.1 h.1.2]
  linear_combination arcFree s (offset c) (x:ℂ)*phaseFree x t^(s+1)*h.pulse_clock t

theorem pulse_step (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    waveG (arcPoint x t) = (Density.base p z x:ℂ)*
      (phaseScale p x z t*phaseUnit (speed p z x*t)) := by
  have hr := Complex.ofReal_ne_zero.mpr (wave_root_pos hp hx hu hz).ne'
  have hg := Complex.ofReal_ne_zero.mpr (Density.geom_pos hx hu).ne'
  have hi : (Density.root p z x:ℂ)*phaseScale p x z t =
      phaseFree x t*frameClock p x z t := by rw [frame_step,mul_div_cancel₀ _ hr]
  have hj : (Density.geom x:ℂ)*phaseFree x t=waveG (arcPoint x t) := by
    rw [phaseFree,mul_div_cancel₀ _ hg]
  have hb : (Density.base p z x:ℂ)=(Density.geom x:ℂ)*Density.root p z x := by
    rw [Density.base,Complex.ofReal_mul] <;> ring
  rw [hb,← mul_assoc,mul_assoc _ (Density.root p z x:ℂ),hi,← mul_assoc,hj,
    mul_assoc,frame_clock_mul,mul_one]

end Patterns.Weighted.AxisFlow
