import Patterns.AxisFlowThinBoth

/-!
# A common coefficient bound on the sector

For either branch the numerator is bounded by
the positive real root plus the boundary term.
Keep the exact height at zero in this estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_front (hR : 0 < R) (hv : 1 ≤ v) (hq : 0 ≤ q) (hy : 0 < y)
    (he : q*y=R) (hb : R*v=R+(n:ℝ)) (hd : 0 < ‖D‖)
    (ha : ‖A‖ ≤ R) (hg : ‖(y:ℂ)/D‖ ≤ g) :
    ‖(A+n)/(D*(v:ℂ))‖ ≤ q*g := by
  have hp := zero_lt_one.trans_le hv
  rw [norm_div,Complex.norm_of_nonneg hy.le,div_le_iff₀ hd] at hg
  rw [norm_div,norm_mul,Complex.norm_of_nonneg hp.le,div_le_iff₀ (mul_pos hd hp)]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_natCast]
  apply le_trans (add_le_add ha le_rfl)
  rw [← hb,← he,mul_assoc q]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg hp.le) hq).trans_eq (by ring)

variable {h : SaddlePoint c z x}

theorem ThinSector.inverse (b : ThinSector h t A B) :
    let U := phaseNative c.p x z t A
    let V := phaseNative c.p x z t B
    0 < ‖U-V‖ ∧ ‖(Density.gap c.p z x:ℂ)/(U-V)‖ ≤ 1+2*((c.p:ℝ)*t) := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hh := (b.physical.inverse (show 0 < c.p from c.hp) hx hu h.weight b.sector).2
  rw [abs_of_nonneg b.pos] at hh
  refine ⟨(half_pos (Density.gap_pos hx h.weight)).trans_le
    (b.physical.gap (show 0 < c.p from c.hp) hx hu h.weight b.sector),?_⟩
  dsimp only
  have ht := norm_sub_norm_le ((Density.gap c.p z x:ℂ)/
    (phaseNative c.p x z t A-phaseNative c.p x z t B)) 1
  rw [norm_one] at ht
  linarith only [ht,hh]

end Patterns.Weighted.AxisFlow
