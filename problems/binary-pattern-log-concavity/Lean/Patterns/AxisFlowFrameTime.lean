import Patterns.AxisFlowSecondMain

/-!
# Removing the total length phase

The saddle speed times the slot count equals
the available length plus one. This identity
removes the dependence on the original Fourier
index from the phase of each branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

def frameExtra (c : Center) := orderAt c+1-slotsAt c

def frameClock (p : ℕ) (x z t : ℝ) :=
  phaseUnit (-AxisPressure.speed p z x*t)

theorem frame_extra (c : Center) :
    frameExtra c ≤ 2 ∧ frameExtra c+(slotsAt c-1) = orderAt c ∧
      (frameExtra c:ℝ) = waveExtra c := by
  have hk := c.hk
  obtain ⟨h₁,h₂,h₃⟩ := slot_range c
  refine ⟨by unfold frameExtra; omega,by unfold frameExtra; omega,?_⟩
  rw [frameExtra,Nat.cast_sub (by omega : slotsAt c ≤ orderAt c+1)]
  unfold orderAt slotsAt waveExtra
  push_cast
  ring

theorem frame_offset (c : Center) : usable c+offset c=c.n := by
  have hn := c.hn
  unfold usable
  apply Nat.sub_add_cancel
  cases hb : c.base <;> cases hs : c.start <;> simp [offset,hb,hs] <;> omega

theorem frame_unit_ne (u : ℝ) : phaseUnit u ≠ 0 := Complex.exp_ne_zero _

theorem frame_phase (n : ℕ) (t : ℝ) : arcPhase n t = phaseUnit (-(n:ℝ)*t) := by
  unfold arcPhase phaseUnit
  congr 1
  push_cast
  ring

theorem SaddlePoint.clock (h : SaddlePoint c z x) (t : ℝ) :
    phaseUnit t^(offset c)*arcPhase c.n t =
      phaseUnit t*frameClock c.p x z t^(slotsAt c) := by
  have hh : (usable c:ℝ)+offset c = c.n := by exact_mod_cast frame_offset c
  rw [frameClock,phase_power,phase_power,frame_phase,← phase_join,← phase_join]
  congr 1
  linarith only [congrArg (fun a => a*t) h.center.balance,congrArg (fun a => a*t) hh]

theorem frame_clock_norm (p : ℕ) (x z t : ℝ) : ‖frameClock p x z t‖ = 1 :=
  phase_norm_one _

theorem frame_clock_mul (p : ℕ) (x z t : ℝ) :
    frameClock p x z t*phaseUnit (AxisPressure.speed p z x*t) = 1 := by
  rw [frameClock,← phase_join,neg_mul,neg_add_cancel]
  simp [phaseUnit]

end Patterns.Weighted.AxisFlow
