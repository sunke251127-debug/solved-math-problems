import Patterns.AxisFlowPulseMass

/-!
# The common factor of all three rows

Remove the free geometric mass and the phase of the
left neighbor in a single step. The exponent of the
free factor that remains is at most two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

theorem pulse_factor (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    (Density.root c.p z x:ℂ)^(slotsAt c-1)*phaseFree x t^frameExtra c*
      frameClock c.p x z t*phaseScale c.p x z t^(slotsAt c-1) =
      phaseFree x t^orderAt c*frameClock c.p x z t^slotsAt c := by
  have hr := Complex.ofReal_ne_zero.mpr (wave_root_pos (show 0 < c.p from c.hp) hx hu hz).ne'
  have hh := congrArg (fun y : ℂ => y^(slotsAt c-1))
    (show (Density.root c.p z x:ℂ)*phaseScale c.p x z t =
      phaseFree x t*frameClock c.p x z t by rw [frame_step,mul_div_cancel₀ _ hr])
  simp only [mul_pow] at hh
  rw [← (frame_extra c).2.1,pow_add,show frameClock c.p x z t^slotsAt c =
    frameClock c.p x z t^(slotsAt c-1)*frameClock c.p x z t by
      rw [← pow_succ,Nat.sub_add_cancel (c.hk.trans (slot_range c).1)]]
  linear_combination phaseFree x t^frameExtra c*frameClock c.p x z t*hh

theorem pulse_front (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    (pulseMass c z x:ℂ)*(↑(pulseGain c.p x z/frameEdge c z x):ℂ) =
      (Density.base c.p z x:ℂ)*arcFree (orderAt c-1) (offset c) x*
        (Density.root c.p z x:ℂ)^(slotsAt c-1) := by
  have hg := Complex.ofReal_ne_zero.mpr
    (zero_lt_one.trans (pulse_gain (show 0 < c.p from c.hp) hx hu hz).1).ne'
  have he := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (pulse_edge c hx hu hz)).ne'
  rw [pulseMass,Complex.ofReal_div,Complex.ofReal_div,pulse_mass c z hx hu]
  field_simp <;> ring

end Patterns.Weighted.AxisFlow
