import Patterns.AxisFlowSlopeReadings

/-!
# Uniform stability of the signed finite-row comparison

The perturbation constant is seven for either side.
Only the size of the required coordinate error will
distinguish the two tests.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

theorem SaddlePoint.scaled_quartic (h : SaddlePoint c z x) (hr : h.range) (o : ArcSide) (u : ℝ) :
    coreQuartic c.k (saddleScale c) (o.orient*slopeWeight c z x)
      ((h.normalized o .count).times u) ((h.normalized o .move).times u)
      ((h.normalized o .rate).times u) = ((h.normalized o .count).times u).mid^4*h.signedBound o := by
  rw [quartic_homogeneous,h.normal_slope hr]
  change _ = (u*(h.normalized o .count).mid)^4*h.signedBound o
  rw [h.normal_count,h.core_count hr,mul_pow,mul_assoc]

theorem SaddlePoint.model_slope (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide)
    (hl : 1/10^10 ≤ E) (he : E ≤ 1/100) (hm : h.modelError o u E) :
    |h.signedBound o-saddlePrediction c z x| ≤ 7*E := by
  have hs := h.sample hr hk o he hm
  have hv : AbsBound (o.orient*slopeWeight c z x) (1/45) := by
    obtain ⟨hw,hb⟩ := h.weight_le hr hk
    rw [AbsBound,abs_mul,o.abs_orient,one_mul,abs_of_nonneg hw]
    exact hb
  obtain ⟨hh,ha⟩ := slope_rounding hk hl
  have ht := hs.transfer hv hh ha (h.scaled_quartic hr o u)
  rw [slope_target_eq,← h.oriented_prediction hr hk o] at ht
  exact ht

end Patterns.Weighted.AxisFlow
