import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Patterns.DimerSignRoot
import Patterns.DimerSignPositiveValue

/-!
# Sign and derivative at the unique zero

After taking the reciprocal, the sign changes in the
opposite direction. The derivative below is for the original
determinant at its zero, in the original weight.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Filter Topology

variable {p : Frame} {b : ℕ} {z Z : ℝ}

theorem Frame.simple (hr : p.r=2*b+1) (hZ : 0 < Z) (he : p.reversed Z⁻¹ = 0) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt p.determinant d Z := by
  have hx := inv_pos.mpr hZ
  have hd := reverse_slope_pos p.lower_nat hr.symm (Frame.previous hr) hx.le
  have hu : HasDerivAt p.reversed (reverseSlope p.r p.coefficient Z⁻¹) Z⁻¹ :=
    reverse_deriv _ _ _
  have hv := (hasDerivAt_pow p.r Z).mul (hu.comp Z (hasDerivAt_inv hZ.ne'))
  refine ⟨_,?_,hv.congr_of_eventuallyEq ?_⟩
  · change ((p.r:ℝ)*Z^(p.r-1))*p.reversed Z⁻¹ +
      Z^p.r * (reverseSlope p.r p.coefficient Z⁻¹ * (-(Z^2)⁻¹)) < 0
    rw [he,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg (pow_pos hZ _) (mul_neg_of_pos_of_neg hd
      (neg_neg_of_pos (by positivity)))
  filter_upwards [Ioi_mem_nhds hZ] with x hx
  exact p.reverse_eq hx

theorem Frame.before (hr : p.r=2*b+1) (he : p.reversed Z⁻¹=0)
    (hz : 0 < z) (hl : z < Z) : 0 < p.determinant z := by
  have hi : Z⁻¹ < z⁻¹ := by simpa only [one_div] using one_div_lt_one_div_of_lt hz hl
  have h := Frame.reverse_strict hr (inv_pos.mpr (hz.trans hl)).le hi
  rw [he] at h
  rw [p.reverse_eq hz]
  exact mul_pos (pow_pos hz _) h

theorem Frame.after (hr : p.r=2*b+1) (he : p.reversed Z⁻¹=0)
    (hZ : 0 < Z) (hl : Z < z) : p.determinant z < 0 := by
  have hi : z⁻¹ < Z⁻¹ := by simpa only [one_div] using one_div_lt_one_div_of_lt hZ hl
  have h := Frame.reverse_strict hr (inv_pos.mpr (hZ.trans hl)).le hi
  rw [he] at h
  rw [p.reverse_eq (hZ.trans hl)]
  exact mul_neg_of_pos_of_neg (pow_pos (hZ.trans hl) _) h

theorem Frame.at_root (hZ : 0 < Z) (he : p.reversed Z⁻¹=0) :
    p.determinant Z = 0 := by
  rw [p.reverse_eq hZ,he,mul_zero]

theorem Frame.iff_zero (hr : p.r=2*b+1) (hZ : 0 < Z) (he : p.reversed Z⁻¹=0)
    (hz : 0 < z) : p.determinant z = 0 ↔ z = Z := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ Frame.at_root hZ he⟩
  rcases lt_trichotomy z Z with hl|hl|hl
  · exact ((Frame.before hr he hz hl).ne' h).elim
  · exact hl
  exact ((Frame.after hr he hZ hl).ne h).elim

end Patterns.Weighted.DimerSign
