import Patterns.AxisFlowFrameReading
import Patterns.AxisFlowCoreRead

/-!
# Normalized readings on the central interval

The error for keeping only the first root is
absolute after normalization by the mass. It
holds at every point of the central interval.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

def SaddlePoint.atAngle (h : SaddlePoint c z x) (d : ArcSide) (w : WavePart)
    (m : WaveMode) (t : ℝ) :=
  w.integrand m (h.panel d) c z (arcPoint x t)*arcPhase c.n t/(waveMass c z x c.k:ℂ)

theorem SaddlePoint.frame_both (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B)
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    h.atAngle d w m t = frameRead w m d c z x t A B+frameRead w m d c z x t B A := by
  rw [atAngle,h.two_phases hk ht hh,add_mul,h.frame_branch,h.frame_branch,← mul_add,
    mul_comm (waveMass c z x c.k:ℂ),mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (h.mass_pos _).ne')]

theorem SaddlePoint.frame_error (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (ht : |waveSD c z x*t| ≤ 10)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B)
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    ‖h.atAngle d w m t-frameRead w m d c z x t A B‖ ≤ 1/10^16 := by
  have hm := h.mass_pos c.k
  apply le_of_mul_le_mul_left _ hm
  rw [← Complex.norm_of_nonneg hm.le,← norm_mul,mul_sub,atAngle,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hm.ne'),← h.frame_branch,← sub_mul,
    norm_mul,phase_norm,mul_one,Complex.norm_of_nonneg hm.le]
  exact (h.one_phase hr he ht hh d w m).trans_eq (by ring)

end Patterns.Weighted.AxisFlow
