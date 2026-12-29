import Patterns.AxisFlowThinFront

/-!
# A proportional error on the companion coefficient

Apply the coefficient estimate before taking
powers of the companion root. The remaining
geometric and clock factors have norm at most one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

variable {h : SaddlePoint c z x}

theorem ThinSector.front (b : ThinSector h t A B) :
    let g := bellHeight (Density.share c.p x z)*(1+2*((c.p:ℝ)*t))
    ‖bellFront c z x t A B‖ ≤ g ∧ ‖bellFront c z x t B A‖ ≤ g := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨hd,hg⟩ := b.inverse
  have hr := wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight
  have hv := b.physical.bound (show 0 < c.p from c.hp) hx hu h.weight
  have hb {X D : ℂ} (hd' : 0 < ‖D‖) (hv' : ‖X‖ ≤ Density.root c.p z x)
      (hg' : ‖(Density.gap c.p z x:ℂ)/D‖ ≤ 1+2*((c.p:ℝ)*t)) :=
    thin_front hr h.frame_edge (le_trans (by norm_num) h.height_range.1)
      (Density.gap_pos hx h.weight) h.height_gap h.height_edge hd' hv' hg'
  dsimp only [bellFront]
  refine ⟨hb hd hv hg,hb ?_ (b.physical.order.trans hv) ?_⟩
  · rwa [norm_sub_rev]
  rwa [norm_div,norm_sub_rev,← norm_div]

theorem ThinSector.factor_le (b : ThinSector h t A B) (U V : ℂ) :
    ‖bellFactor c z x t U V‖ ≤ ‖bellFront c z x t U V‖ := by
  rw [bellFactor,norm_mul,norm_mul,norm_pow,frame_clock_norm,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) b.free.1)

theorem ThinSector.lead (b : ThinSector h t A B) :
    let g := bellHeight (Density.share c.p x z)*(1+2*((c.p:ℝ)*t))
    ‖bellLead c z x t A B‖ ≤ ‖A‖^(slotsAt c-1)*g ∧
    ‖bellLead c z x t B A‖ ≤
      thinPower (slotsAt c) (Density.share c.p x z)*‖A‖^(slotsAt c-1)*g := by
  simp only [bellLead,norm_mul,norm_pow]
  exact ⟨mul_le_mul_of_nonneg_left ((b.factor_le A B).trans b.front.1) (by positivity),
    mul_le_mul b.power ((b.factor_le B A).trans b.front.2) (norm_nonneg _)
      ((pow_nonneg (norm_nonneg _) _).trans b.power)⟩

end Patterns.Weighted.AxisFlow
