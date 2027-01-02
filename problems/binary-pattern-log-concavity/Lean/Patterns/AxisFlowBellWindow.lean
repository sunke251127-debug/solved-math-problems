import Patterns.AxisFlowBellPower

/-!
# The standardized central window

Use an angle nonnegative on the positive half
of the integration interval. Both smallness
conditions below are explicit and do not depend
on the share of ordinary tiles.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

structure BellWindow (h : SaddlePoint c z x) (t : ℝ) (A B : ℂ) : Prop where
  range : h.range
  pos : 0 ≤ t
  narrow : (c.p:ℝ)*t ≤ 1/100
  center : waveSD c z x*t ≤ 10
  pair : PhasePair c.p x (Density.share c.p x z) t A B

variable {h : SaddlePoint c z x}

theorem BellWindow.absolute (b : BellWindow h t A B) : |waveSD c z x*t| ≤ 10 := by
  rw [abs_of_nonneg (mul_nonneg h.sd_pos.le b.pos)]
  exact b.center

theorem BellWindow.sector (b : BellWindow h t A B) : (c.p:ℝ)*|t| ≤ 2 := by
  rw [abs_of_nonneg b.pos]
  linarith only [b.narrow]

theorem BellWindow.power (b : BellWindow h t A B) :
    let u := waveSD c z x*t
    ‖A^(slotsAt c-1)-(bellModel u:ℂ)‖ ≤ (9*u^2+1)*((c.p:ℝ)*t)*bellWeight u := by
  have hk := b.range.2.1
  have hr := hk.trans (slot_range c).1
  have hh := h.bell_root b.range b.pos (by linarith only [b.narrow]) b.absolute b.pair
  have ht := b.pos
  exact bell_power (by omega : 6 ≤ slotsAt c) (by positivity) b.narrow (by positivity)
    (mul_div_cancel₀ _ (slots_pos c).ne') (h.bell_spread b.range t) hh
    (h.bell_near hk b.absolute b.pair)

theorem SaddlePoint.speed_le (h : SaddlePoint c z x) (hr : h.range) :
    AxisPressure.speed c.p z x ≤ (c.p:ℝ) := by
  have hk := hr.2.1
  linarith only [h.center.short hr.2.2.2.1 hr.1 (by omega),Nat.cast_nonneg (α:=ℝ) c.p]

theorem BellWindow.free (b : BellWindow h t A B) :
    ‖phaseFree x t‖ ≤ 1 ∧ ‖phaseFree x t-1‖ ≤ (c.p:ℝ)*t := by
  obtain ⟨hx,hu⟩ := h.center.1
  constructor
  · rw [phase_free_norm hx hu]
    exact (wave_decay hu (arc_norm hx.le _)).2
  apply (mark_free_step hx hu t).trans
  rw [abs_of_nonneg b.pos]
  exact mul_le_mul_of_nonneg_right (h.geom_bound b.range) b.pos

theorem BellWindow.clock (b : BellWindow h t A B) :
    ‖frameClock c.p x z t-1‖ ≤ (c.p:ℝ)*t := by
  rw [frameClock]
  apply (phase_unit_le _).trans
  rw [abs_mul,abs_neg,abs_of_pos h.focus_speed,abs_of_nonneg b.pos]
  exact mul_le_mul_of_nonneg_right (h.speed_le b.range) b.pos

end Patterns.Weighted.AxisFlow
