import Patterns.AxisFlowThinRelative

/-!
# Both count branches on the whole sector

The common phase normalization cancels from
the ratio. In particular the bound on powers
does not require differentiating either root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

variable {h : SaddlePoint c z x}

theorem ThinSector.ratio (b : ThinSector h t A B) :
    ‖B‖ ≤ thinRatio (Density.share c.p x z)*‖A‖ := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hu h.weight
  have hd := branch_delta (show 0 < c.p from c.hp) hx hu t
  rw [abs_of_nonneg b.pos] at hd
  have hh := (b.physical.rotated (show 0 < c.p from c.hp) hx hu h.weight b.sector).thin_ratio he hf
    (by linarith only [hd,b.narrow])
  rw [ellipse_root_norm (show 0 < c.p from c.hp) hx hu h.weight,ellipse_root_norm (show 0 < c.p from c.hp) hx hu h.weight,
    ← mul_div_assoc,div_le_div_iff_of_pos_right (wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight),
    phaseNative,phaseNative,norm_div,norm_div,← mul_div_assoc,
    div_le_div_iff_of_pos_right (norm_pos_iff.mpr (phase_scale_ne (show 0 < c.p from c.hp) hx hu h.weight t))] at hh
  exact hh

theorem ThinSector.power (b : ThinSector h t A B) :
    ‖B‖^(slotsAt c-1) ≤ thinPower (slotsAt c) (Density.share c.p x z)*‖A‖^(slotsAt c-1) := by
  rw [thinPower,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) b.ratio _

theorem ThinSector.both (b : ThinSector h t A B)
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    h.atAngle d w m t = frameRead w m d c z x t A B+frameRead w m d c z x t B A := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hd := b.physical.separated (show 0 < c.p from c.hp) hx hu h.weight b.sector
  have hn := sub_ne_zero.mp (norm_pos_iff.mp
    ((half_pos (wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight)).trans_le hd))
  have hh : w.integrand m (h.panel d) c z (arcPoint x t) =
      phaseLeading w m d c z x t A B+phaseLeading w m d c z x t B A := by
    rw [h.factored d b.physical.lin b.physical.prod hn]
    exact second_ratio _ _ _ _
  rw [SaddlePoint.atAngle,hh,add_mul,h.frame_branch,h.frame_branch,← mul_add,
    mul_comm (waveMass c z x c.k:ℂ),mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (h.mass_pos _).ne')]

end Patterns.Weighted.AxisFlow
