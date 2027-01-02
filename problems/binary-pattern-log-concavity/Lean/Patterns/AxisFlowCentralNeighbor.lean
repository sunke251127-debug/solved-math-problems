import Patterns.AxisFlowCentralAmplitude

/-!
# Stability of the scaled neighboring difference

The comparison point has unit neighboring factor
and a purely imaginary difference. Near that point
both scaled differences are at most twice the
standardized frequency.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

variable {h : SaddlePoint c z x}

structure CentralNear (Y Z X : ℂ) (u v : ℝ) : Prop where
  coord : 0 ≤ u
  band : 0 ≤ v
  norm : ‖Y‖ ≤ 1
  delta : ‖Y-1‖ ≤ 2*v
  actual : ‖Z‖ ≤ 2*u
  ideal : ‖X‖ ≤ 2*u
  err : ‖Z-X‖ ≤ 6*v*u

theorem BellWindow.central_near (b : BellWindow h t A B)
    (hk : 1000000000000000000 ≤ c.k) :
    let u := waveSD c z x*t
    let Y := bellNeighbor c z x t A
    CentralNear Y (bellDiff (saddleScale c) Y) (Complex.I*↑(focusDrift c z x*u))
      u ((c.p:ℝ)*t) := by
  obtain ⟨hy,hd,_,he⟩ := b.neighbor
  have hu := b.coord
  have hv := b.band
  have hg := h.drift_le b.range hk
  have hx : ‖Complex.I*↑(focusDrift c z x*(waveSD c z x*t))‖ ≤ 251/250*(waveSD c z x*t) := by
    rw [central_imag,abs_of_nonneg (mul_nonneg h.drift_pos.le hu)]
    exact mul_le_mul_of_nonneg_right hg hu
  have hl := mul_le_mul_of_nonneg_right hg (mul_nonneg hv hu)
  refine ⟨hu,hv,hy,hd,?_,by linarith only [hx,hu],?_⟩
  · have hn := norm_sub_norm_le (bellDiff (saddleScale c) (bellNeighbor c z x t A))
      (Complex.I*↑(focusDrift c z x*(waveSD c z x*t)))
    linarith only [hn,hx,he,hl,mul_le_mul_of_nonneg_right b.narrow hu,hu]
  linarith only [he,hl,mul_nonneg hv hu]

end Patterns.Weighted.AxisFlow
