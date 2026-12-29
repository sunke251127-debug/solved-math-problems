import Patterns.AxisFlowBellWindow

/-!
# Agreement of the two choices of leading root

A branch of maximal physical modulus is close
to the real positive root. Its centered value
is therefore too near one to be the second root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_label (hr : 0 < R) (ha : ‖U-(R:ℂ)‖ ≤ g*R)
    (hx : ‖X‖ ≤ 1) (hy : ‖X-1‖ ≤ 2*g) (he : X*U=(R:ℂ)*B) :
    ‖B-1‖ ≤ 3*g := by
  have hd := norm_add_le (X*(U-R)) ((R:ℂ)*(X-1))
  rw [show X*(U-R)+(R:ℂ)*(X-1) = (R:ℂ)*(B-1) by linear_combination he,
    norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg hr.le] at hd
  apply le_of_mul_le_mul_left _ hr
  linarith only [hd,ha,mul_le_of_le_one_left (norm_nonneg (U-R)) hx,
    mul_le_mul_of_nonneg_left hy hr.le]

variable {h : SaddlePoint c z x}

theorem BellWindow.physical (b : BellWindow h t A B) :
    PhysicalPair c.p x z t (phaseNative c.p x z t A) (phaseNative c.p x z t B) := by
  obtain ⟨hx,hu⟩ := h.center.1
  rcases b.pair.by_modulus (show 0 < c.p from c.hp) hx hu h.weight with hh|hh
  · exact hh
  have hd := (hh.near (show 0 < c.p from c.hp) hx hu h.weight b.sector).1
  rw [abs_of_nonneg b.pos] at hd
  obtain ⟨ha,hb⟩ := mark_product b.free.1 (frame_clock_norm c.p x z t).le b.free.2 b.clock
  have hl := bell_label (wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight) hd ha hb (frame_step_back (show 0 < c.p from c.hp) hx hu h.weight t B)
  exfalso
  linarith only [hl,b.narrow,(h.central_pair b.range.2.1 b.absolute b.pair).2.1]

end Patterns.Weighted.AxisFlow
