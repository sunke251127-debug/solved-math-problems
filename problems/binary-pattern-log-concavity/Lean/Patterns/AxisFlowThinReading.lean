import Patterns.AxisFlowThinCompanion

/-!
# Two explicit real errors on the central interval

Use the model at minus one and zero for the
middle and at zero and the pressure profile for
twice the curvature. The second reading costs
four slots per unit of companion mass.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

variable {h : SaddlePoint c z x}

theorem BellWindow.thin_reading (b : BellWindow h t A B)
    (hn : 400000*(c.p:ℝ) ≤ waveSD c z x) (d : ArcSide) :
    let u := waveSD c z x*t
    let e := Density.share c.p x z
    let g := Density.profile c.p x z
    let y := thinPower (slotsAt c) e
    |(h.atAngle d .mid .count t).re-bellTarget (-1) 0 e u| ≤ thinError 0 y e u ∧
    |2*(h.atAngle d .curv .count t).re-bellTarget 0 g e u| ≤
      thinError g (4*slotsAt c*y) e u := by
  have hm := (thin_middle d c z x t b.thin.unit.2 A).trans (b.companion hn)
  have hc := (thin_curvature d c z x t b.thin.unit.2 A).trans
    (mul_le_mul_of_nonneg_right (b.companion hn) (by positivity))
  have hh := b.comparison (q:=0) le_rfl zero_le_one d
  simp only [Complex.ofReal_zero,zero_mul,sub_zero] at hh
  dsimp only
  rw [b.thin.both d .mid .count,b.thin.both d .curv .count,← h.drift_profile]
  refine ⟨thin_project (b.mid_error d) hm le_rfl (b.thin_small hn),?_⟩
  rw [show 2*(frameRead .curv .count d c z x t A B+
    frameRead .curv .count d c z x t B A).re =
    (2*frameRead .curv .count d c z x t A B+2*frameRead .curv .count d c z x t B A).re by
      rw [← mul_add]; simp only [two_mul,Complex.add_re]]
  apply thin_project hh _ (by positivity) (b.thin_small hn)
  exact hc.trans_eq (by ring)

end Patterns.Weighted.AxisFlow
