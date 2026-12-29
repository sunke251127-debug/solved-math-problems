import Patterns.AxisFlowSlopeTailIntegral

/-!
# A central integral for each of the nine normalized readings

The error includes the entire omitted part of the circle
and the exponentially small contribution of the second
root in the outer interval. No upper bound on the inverse
of the standard deviation is required.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

open scoped Real

theorem SaddlePoint.central_normalized (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.normalized o m)-m.normalizer c z x*h.centralTrack o m w| ≤ 1/5000000 := by
  obtain ⟨hn,hu⟩ := h.normalizer_le hr hk m
  have ht := track_cost_pos (by norm_num : (0:ℝ) ≤ 4)
  have hv := h.central_bound hr (h.outer_small hr (by omega : 5000000 ≤ c.k))
    (div_nonneg ht.le hn.le) o m w (fun _ ha hb => h.slope_outer hr hk ha hb o m w)
  rw [normalized,ArcTriple.times_read,← mul_sub,abs_mul,abs_of_pos hn]
  apply (mul_le_mul_of_nonneg_left hv hn.le).trans
  rw [mul_add,← mul_div_assoc _ (trackCost 4/m.normalizer c z x) π,mul_div_cancel₀ _ hn.ne']
  have hp : trackCost 4/π ≤ 1/6000000 := by
    rw [div_le_iff₀ Real.pi_pos,trackCost,trackBudget]
    linarith only [Real.pi_gt_three]
  linarith only [hp,hu]

end Patterns.Weighted.AxisFlow
