import Patterns.AxisFlowBellNeighbor

/-!
# The adjacent coordinate on the central interval

Record all four inequalities for the shift in
the units used for the three count coordinates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

variable {h : SaddlePoint c z x}

theorem BellWindow.neighbor (b : BellWindow h t A B) :
    let Y := bellNeighbor c z x t A
    let u := waveSD c z x*t
    let v := (c.p:ℝ)*t
    let g := focusDrift c z x
    ‖Y‖ ≤ 1 ∧ ‖Y-1‖ ≤ 2*v ∧ ‖bellDiff (saddleScale c) Y‖ ≤ (1+g)*u ∧
      ‖bellDiff (saddleScale c) Y-Complex.I*↑(g*u)‖ ≤ 2*(1+g)*v*u := by
  obtain ⟨hx,hu⟩ := h.center.1
  have ha : ‖A‖ ≤ 1 := (b.pair.cut (show 0 < c.p from c.hp) hx hu h.weight).1.trans
    (wave_decay hu (arc_norm hx.le _)).2
  exact bell_neighbor (saddle_scale_pos c) b.band b.narrow b.coord h.drift_pos.le
    (mul_nonneg h.focus_speed.le b.pos) (mul_le_mul_of_nonneg_right (h.speed_le b.range) b.pos)
    (h.drift_mul t).symm ha b.distance.1 b.distance.2

def bellForm (q l : ℝ) (Y : ℂ) :=
  -(bellDiff l Y)^2-(q:ℂ)*Y

theorem bell_form_eq (d : ArcSide) (c : Center) (z x t q : ℝ) (A B : ℂ) :
    2*frameRead .curv .count d c z x t A B-(q:ℂ)*frameRead .mid .count d c z x t A B =
      bellLead c z x t A B*bellForm q (saddleScale c) (bellNeighbor c z x t A) := by
  simp only [frameRead,framePower,frameAmp,WaveMode.level,WaveMode.step,WavePart.form,
    bellLead,bellFactor,bellFront,bellForm,bellDiff,bellNeighbor,div_eq_mul_inv]
  ring

end Patterns.Weighted.AxisFlow
