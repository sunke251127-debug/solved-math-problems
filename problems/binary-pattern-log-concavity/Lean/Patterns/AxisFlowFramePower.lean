import Patterns.AxisFlowFrameOrder

/-!
# A single remaining power in the moving frame

Combine the order and root factors before
raising to the slot count. The large phase
and the positive growth have both disappeared.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

theorem frame_step (p : ℕ) (x z t : ℝ) :
    phaseScale p x z t =
      phaseFree x t*frameClock p x z t/(Density.root p z x:ℂ) := rfl

theorem frame_step_back (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (t : ℝ) (A : ℂ) :
    phaseFree x t*frameClock p x z t*phaseNative p x z t A =
      (Density.root p z x:ℂ)*A := by
  have hn := phase_scale_ne hp hx hu hz t
  have hr := Complex.ofReal_ne_zero.mpr (wave_root_pos hp hx hu hz).ne'
  have hh := mul_div_cancel₀ A hn
  rw [frame_step] at hh
  rw [phaseNative,frame_step]
  calc
    _ = (Density.root p z x:ℂ)*
        (phaseFree x t*frameClock p x z t/Density.root p z x)*
          (A/(phaseFree x t*frameClock p x z t/Density.root p z x)) := by
      rw [mul_div_cancel₀ _ hr]
    _ = _ := by rw [mul_assoc,hh]

def framePower (c : Center) (x z t : ℝ) (A : ℂ) :=
  phaseFree x t^frameExtra c*frameClock c.p x z t*A^(slotsAt c-1)

theorem SaddlePoint.stripped (h : SaddlePoint c z x) (t : ℝ) (A : ℂ) :
    phaseFree x t^orderAt c*frameClock c.p x z t^slotsAt c*
      phaseNative c.p x z t A^(slotsAt c-1) =
        (Density.root c.p z x:ℂ)^(slotsAt c-1)*framePower c x z t A := by
  have hs := c.hk.trans (slot_range c).1
  have ht := congrArg (fun y => y^(slotsAt c-1))
    (frame_step_back (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight t A)
  change (phaseFree x t*frameClock c.p x z t*phaseNative c.p x z t A)^(slotsAt c-1) =
    ((Density.root c.p z x:ℂ)*A)^(slotsAt c-1) at ht
  simp only [mul_pow] at ht
  rw [framePower,← (frame_extra c).2.1,pow_add,show frameClock c.p x z t^slotsAt c =
    frameClock c.p x z t^(slotsAt c-1)*frameClock c.p x z t by
      rw [← pow_succ,Nat.sub_add_cancel hs]]
  linear_combination phaseFree x t^frameExtra c*frameClock c.p x z t*ht

theorem SaddlePoint.frame_power (h : SaddlePoint c z x) (t : ℝ) (A : ℂ) :
    wavePower c (c.k-1) (arcPoint x t) (phaseNative c.p x z t A)*arcPhase c.n t =
      arcFree (orderAt c-1) (offset c) x*(Density.root c.p z x:ℂ)^(slotsAt c-1)*
        framePower c x z t A := by
  have hk := c.hk
  obtain ⟨hr,hs,_⟩ := slot_range c
  rw [wavePower,mul_right_comm,h.frame_free,show c.k-1+degreeShift c = orderAt c-1 by
      unfold orderAt; omega,show c.k-1+rowShift c = slotsAt c-1 by unfold slotsAt; omega,
    Nat.sub_add_cancel (hk.trans hs)]
  linear_combination arcFree (orderAt c-1) (offset c) (x:ℂ)*h.stripped t A

end Patterns.Weighted.AxisFlow
