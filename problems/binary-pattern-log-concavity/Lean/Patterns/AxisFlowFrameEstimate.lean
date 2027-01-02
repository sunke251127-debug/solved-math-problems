import Patterns.AxisFlowFramePolynomial

/-!
# A finite central expression with an explicit error

The error consists of the second branch, when
discarded, and a term proportional to the modulus
of the leading amplitude.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

def frameEstimate (w : WavePart) (m : WaveMode) (d : ArcSide) (c : Center)
    (z x t : ℝ) (A B : ℂ) :=
  phaseFree x t^frameExtra c*frameClock c.p x z t*
    Complex.exp (framePotential (slotsAt c-1) A)*frameAmp w m d c z x t A B

theorem SaddlePoint.frame_estimate (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B)
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    ‖frameRead w m d c z x t A B-frameEstimate w m d c z x t A B‖ ≤
      2/10^17*‖frameAmp w m d c z x t A B‖ := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hp : ‖phaseFree x t‖ ≤ 1 := by
    rw [phase_free_norm hx hu]
    exact (wave_decay hu (arc_norm hx.le t)).2
  rw [frameRead,framePower,frameEstimate,← sub_mul,← mul_sub,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_mul,norm_mul,frame_clock_norm,mul_one,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)).trans
    (h.leading_power hk ht hh)

theorem SaddlePoint.frame_single (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (ht : |waveSD c z x*t| ≤ 10)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B)
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    ‖h.atAngle d w m t-frameEstimate w m d c z x t A B‖ ≤
      1/10^16+2/10^17*‖frameAmp w m d c z x t A B‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (frameRead w m d c z x t A B) _).trans
    (add_le_add (h.frame_error hr he ht hh d w m) (h.frame_estimate hr.2.1 ht hh d w m))

end Patterns.Weighted.AxisFlow
