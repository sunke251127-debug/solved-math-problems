import Patterns.AxisFlowThinSector

/-!
# Physical labeling throughout the sector

The clock and free factors move the leading
physical root by at most twice the angular
width after rescaling.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

variable {h : SaddlePoint c z x}

theorem ThinSector.free (b : ThinSector h t A B) :
    ‖phaseFree x t‖ ≤ 1 ∧ ‖phaseFree x t-1‖ ≤ (c.p:ℝ)*t := by
  obtain ⟨hx,hu⟩ := h.center.1
  constructor
  · rw [phase_free_norm hx hu]
    exact (wave_decay hu (arc_norm hx.le _)).2
  apply (mark_free_step hx hu t).trans
  rw [abs_of_nonneg b.pos]
  exact mul_le_mul_of_nonneg_right (h.geom_bound b.range) b.pos

theorem ThinSector.clock (b : ThinSector h t A B) :
    ‖frameClock c.p x z t-1‖ ≤ (c.p:ℝ)*t := by
  rw [frameClock]
  apply (phase_unit_le _).trans
  rw [abs_mul,abs_neg,abs_of_pos h.focus_speed,abs_of_nonneg b.pos]
  exact mul_le_mul_of_nonneg_right (h.speed_le b.range) b.pos

theorem ThinSector.physical (b : ThinSector h t A B) :
    PhysicalPair c.p x z t (phaseNative c.p x z t A) (phaseNative c.p x z t B) := by
  obtain ⟨hx,hu⟩ := h.center.1
  rcases b.pair.by_modulus (show 0 < c.p from c.hp) hx hu h.weight with hh|hh
  · exact hh
  have hd := (hh.near (show 0 < c.p from c.hp) hx hu h.weight b.sector).1
  rw [abs_of_nonneg b.pos] at hd
  obtain ⟨ha,hb⟩ := mark_product b.free.1 (frame_clock_norm c.p x z t).le b.free.2 b.clock
  have hl := bell_label (wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight) hd ha hb (frame_step_back (show 0 < c.p from c.hp) hx hu h.weight t B)
  exfalso
  linarith only [hl,b.narrow,b.far]

end Patterns.Weighted.AxisFlow
