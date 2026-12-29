import Patterns.AxisFlowThinDamping

/-!
# Count amplitudes after ten standard deviations

Use the displacement estimate on the larger
root. For the other root the direct bound costs
the slot count, weighted by the relative power.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

variable {h : SaddlePoint c z x}

theorem ThinSector.coefficients (b : ThinSector h t A B) :
    ‖bellLead c z x t A B‖ ≤ 2*‖A‖^(slotsAt c-1) ∧
    ‖bellLead c z x t B A‖ ≤
      2*‖A‖^(slotsAt c-1)*thinPower (slotsAt c) (Density.share c.p x z) := by
  have ht := b.pos
  have hv : bellHeight (Density.share c.p x z)*(1+2*((c.p:ℝ)*t)) ≤ 2 := by
    apply (mul_le_of_le_one_left (by positivity) h.height_range.2).trans
    linarith only [b.narrow]
  have hp := thin_pos (slotsAt c) (Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight).1
  constructor
  · exact b.lead.1.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring))
  exact b.lead.2.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring))

theorem ThinSector.mid_tail (b : ThinSector h t A B) (d : ArcSide) :
    let m := ‖A‖^(slotsAt c-1)
    ‖h.atAngle d .mid .count t‖ ≤ 2*m+2*m*thinPower (slotsAt c) (Density.share c.p x z) := by
  dsimp only
  rw [b.both]
  exact (norm_add_le _ _).trans (add_le_add
    ((thin_middle d c z x t b.unit.1 B).trans b.coefficients.1)
    ((thin_middle d c z x t b.unit.2 A).trans b.coefficients.2))

theorem ThinSector.curv_main (b : ThinSector h t A B) (hu : 10 ≤ waveSD c z x*t)
    (d : ArcSide) :
    ‖frameRead .curv .count d c z x t A B‖ ≤
      ‖A‖^(slotsAt c-1)*(focusBudget (focusDrift c z x)*(waveSD c z x*t/10)^4) := by
  have hs := saddle_scale_pos c
  have hm := (h.focus_norm b.sector b.physical b.unit.1 d .curv).trans
    (focus_square h.drift_pos.le hu (by positivity)
      (h.focus_displacement b.range.2.1 b.pos b.close))
  rw [frameRead,norm_mul]
  exact mul_le_mul (frame_norm h.center.1.1 h.center.1.2 _ _ _ _) hm
    (norm_nonneg _) (by positivity)

end Patterns.Weighted.AxisFlow
