import Patterns.AxisFlowThinLower

/-!
# A sector independent of the number of slots

The second centered root has distance at least
one half from one. On the whole sector this
determines the ordering by physical modulus.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

structure ThinSector (h : SaddlePoint c z x) (t : ℝ) (A B : ℂ) : Prop where
  range : h.range
  pos : 0 ≤ t
  narrow : (c.p:ℝ)*t ≤ 1/100
  pair : PhasePair c.p x (Density.share c.p x z) t A B

variable {h : SaddlePoint c z x}

theorem BellWindow.thin (b : BellWindow h t A B) : ThinSector h t A B :=
  ⟨b.range,b.pos,b.narrow,b.pair⟩

theorem ThinSector.sector (b : ThinSector h t A B) : (c.p:ℝ)*|t| ≤ 2 := by
  rw [abs_of_nonneg b.pos]
  linarith only [b.narrow]

theorem ThinSector.far (b : ThinSector h t A B) : 1/2 ≤ ‖B-1‖ := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hu h.weight
  linarith only [(wave_ratio_range he hf).1,b.pair.sum (show 0 < c.p from c.hp) hx hu he hf,b.pair.closest]

theorem ThinSector.close (b : ThinSector h t A B) :
    ‖A-1‖ ≤ 5*((waveSD c z x*t)^2/(slotsAt c:ℝ)) := by
  linarith only [h.focus_product b.pair,mul_le_mul_of_nonneg_left b.far (norm_nonneg (A-1)),
    norm_nonneg (A-1)]

theorem ThinSector.unit (b : ThinSector h t A B) : ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨ha,hb⟩ := b.pair.cut (show 0 < c.p from c.hp) hx hu h.weight
  have ht : waveCut x t ≤ 1 := (wave_decay hu (arc_norm hx.le t)).2
  exact ⟨ha.trans ht,hb.trans ht⟩

end Patterns.Weighted.AxisFlow
