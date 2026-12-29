import Patterns.AxisFlowAngleScale

/-!
# Suppression of both characteristic roots

The estimate is symmetric and applies through
collisions. In the scaled coordinates the geometric
attenuation multiplies the phase loss.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_physical (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hs : arcStep p (arcPoint x t) = U+V)
    (hd : (z:ℂ)*arcPoint x t^p = -(U*V)) :
    ‖U‖ ≤ Density.root p z x*(1-angleLoss p x (Density.share p x z) t) := by
  have hg : 0 < Density.gap p z x := Density.gap_pos hx hz
  have hm := Density.words_pos hp hx hu
  apply le_of_mul_le_mul_left _ (show 0 < 2*Density.gap p z x^2*Density.words p x by positivity)
  linarith only [angle_pay hp hx hu hz t,angle_root_gap hp hx hu hz hs hd]

theorem PhasePair.angle (h : PhasePair p x (Density.share p x z) t A B) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    ‖A‖ ≤ waveCut x t*(1-angleLoss p x (Density.share p x z) t) ∧
    ‖B‖ ≤ waveCut x t*(1-angleLoss p x (Density.share p x z) t) := by
  obtain ⟨hs,hd⟩ := h.physical hp hx hu hz
  have hh (U : ℂ) (hm : ‖U/phaseScale p x z t‖ ≤
      Density.root p z x*(1-angleLoss p x (Density.share p x z) t)) :
      ‖U‖ ≤ waveCut x t*(1-angleLoss p x (Density.share p x z) t) := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (phase_scale_ne hp hx hu hz t)),
      phase_scale_norm hp hx hu hz,mul_right_comm,mul_div_cancel₀ _ (wave_root_pos hp hx hu hz).ne'] at hm
    exact hm
  refine ⟨hh A (angle_physical hp hx hu hz hs hd),hh B ?_⟩
  rw [add_comm] at hs
  rw [mul_comm (A/phaseScale p x z t)] at hd
  exact angle_physical hp hx hu hz hs hd

end Patterns.Weighted.AxisFlow
