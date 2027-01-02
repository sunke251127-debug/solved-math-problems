import Patterns.AxisFlowPhaseCoefficients
import Patterns.AxisFlowPhaseSeparate

/-!
# Returning to the physical characteristic roots

Undo the change of scale. Either tilted root is
bounded by the geometric attenuation, even if
the roots coincide outside the central region.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem WaveBudget.root_bound (h : WaveBudget X Z R) (hs : X=A+B) (hz : Z= -(A*B)) :
    ‖A‖ ≤ R := by
  have he : A^2=X*A+Z := by rw [hs,hz]; ring
  have ht := norm_add_le (X*A) Z
  rw [← he,norm_pow,norm_mul] at ht
  by_contra! hh
  have hd : 0 < ‖A‖+R-‖X‖ := by linarith only [h.pos,h.step,hh]
  linarith only [ht,h.le,mul_pos (sub_pos.mpr hh) hd]

theorem PhasePair.physical (h : PhasePair p x (Density.share p x z) t A B) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    arcStep p (arcPoint x t) = A/phaseScale p x z t+B/phaseScale p x z t ∧
      (z:ℂ)*arcPoint x t^p = -((A/phaseScale p x z t)*(B/phaseScale p x z t)) := by
  have hs := h.lin
  have hh := h.const
  have hw := phase_scale_ne hp hx hu hz t
  rw [phase_linear_eq hp hx hu hz] at hs
  rw [phase_constant_eq hp hx hu hz] at hh
  rw [← add_div,div_mul_div_comm,← neg_div,← sq]
  exact ⟨(eq_div_iff hw).mpr hs,(eq_div_iff (pow_ne_zero _ hw)).mpr hh⟩

theorem PhasePair.cut (h : PhasePair p x (Density.share p x z) t A B) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    ‖A‖ ≤ waveCut x t ∧ ‖B‖ ≤ waveCut x t := by
  obtain ⟨hs,ht⟩ := h.physical hp hx hu hz
  have hh := wave_budget hp hx hu hz (arc_norm hx.le t)
  have hm (U : ℂ) (hu' : ‖U/phaseScale p x z t‖ ≤ Density.root p z x) :
      ‖U‖ ≤ waveCut x t := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (phase_scale_ne hp hx hu hz t)),
      phase_scale_norm hp hx hu hz,mul_div_cancel₀ _ (wave_root_pos hp hx hu hz).ne'] at hu'
    exact hu'
  refine ⟨hm A (hh.root_bound hs ht),hm B ?_⟩
  rw [add_comm] at hs
  rw [mul_comm (A/_)] at ht
  exact hh.root_bound hs ht

end Patterns.Weighted.AxisFlow
