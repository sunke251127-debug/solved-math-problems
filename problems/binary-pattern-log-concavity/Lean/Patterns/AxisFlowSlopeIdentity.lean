import Patterns.AxisFlowSlopeScale

/-!
# Recovering the prediction from the signed coefficients

Working with the variance before cancelling p gives
a direct algebraic identity. The orientation term in
the shifted curvature cancels the move contribution.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem SaddlePoint.drift_eq (h : SaddlePoint c z x) :
    focusDrift c z x = speed c.p z x/Real.sqrt (slopeSpread c z x) := by
  change saddleScale c*speed c.p z x/(saddleScale c*Real.sqrt (slopeSpread c z x)) = _
  rw [mul_div_mul_left _ _ (saddle_scale_pos c).ne']

theorem SaddlePoint.gain_product (h : SaddlePoint c z x) :
    focusDrift c z x*slopeGain c z x = speed c.p z x*slopeBeta c z x/slopeSpread c z x := by
  rw [h.drift_eq,slopeGain,div_mul_div_comm,← sq,Real.sq_sqrt h.spread_pos.le]

theorem RadialData.slope_eq (h : RadialData a b q d e) (ht : 0 < t) :
    radialSlope a b q d e =
      2*(t*radialSpeed a d e*(t^2*radialFixed a b q e/(2*(t*d)))/(t^2*radialVar a b q d e))-
      radialRatio a b q d e*(t^2*radialQuadratic a b q d e)/(t^2*radialVar a b q d e) := by
  have hm := h.speed_pos
  have hv := h.variance_pos
  have hd := h.pos
  unfold radialSlope radialRatio
  field_simp <;> ring

theorem SaddlePoint.prediction (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    saddlePrediction c z x = 2*(focusDrift c z x*slopeGain c z x)-
      focusDrift c z x^2*slopeBend c z x/slopeSpread c z x := by
  have hp : 0 < c.p := c.hp
  have hl : saddleLoss c.p x = (c.p:ℝ)*radialLoss c.p x := by
    rw [radialLoss,mul_div_cancel₀ _ (by positivity)]
  rw [h.gain_product,h.drift_profile,radial_profile hp,slopeSpread,radial_var hp,
    speed,radial_speed hp,slopeBeta,slopeMove,radial_fixed hp,hl]
  exact (h.radial_data hr hk).slope_eq (Nat.cast_pos.mpr hp)

theorem SaddlePoint.oriented_prediction (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) :
    saddlePrediction c z x = 2*(focusDrift c z x*slopeGain c z x-
      focusDrift c z x^2*slopeCurve o c z x)-o.orient*slopeWeight c z x*focusDrift c z x^2 := by
  have hv := h.spread_pos
  rw [h.prediction hr hk,slopeCurve,slopeWeight]
  field_simp <;> ring

end Patterns.Weighted.AxisFlow
