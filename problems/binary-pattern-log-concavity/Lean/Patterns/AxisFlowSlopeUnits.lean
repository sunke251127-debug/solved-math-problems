import Patterns.AxisFlowPreciseWitness
import Patterns.AxisFlowCoreValues

/-!
# A common scale for the count, move and rate integrals

Only the move readings need an extra normalization.
It cancels the factor p divided by the standard deviation
of a single step. The compensating coefficient in the
quartic involves the variance of that step.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def slopeSpread (c : Center) (z x : ℝ) := Density.spread c.p x (Density.share c.p x z)
def slopeBeta (c : Center) (z x : ℝ) := slopeMove c.p x (Density.share c.p x z)
def slopeUnit (c : Center) (z x : ℝ) := Real.sqrt (slopeSpread c z x)/(c.p:ℝ)
def slopeGain (c : Center) (z x : ℝ) := slopeBeta c z x/Real.sqrt (slopeSpread c z x)
def slopeWeight (c : Center) (z x : ℝ) := slopeBeta c z x/slopeSpread c z x
def slopeBend (c : Center) (z x : ℝ) :=
  (c.p:ℝ)^2*radialQuadratic (width c.p x) (1/(c.p:ℝ)) (Density.geom (x^c.p))
    (radialLoss c.p x) (Density.share c.p x z)
def slopeCurve (o : ArcSide) (c : Center) (z x : ℝ) :=
  (slopeBend c z x-o.orient*slopeBeta c z x)/(2*slopeSpread c z x)

theorem SaddlePoint.spread_pos (h : SaddlePoint c z x) : 0 < slopeSpread c z x := by
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp h.center.1.1 h.center.1.2 h.weight
  exact Density.spread_pos hp h.center.1.1 h.center.1.2 he hf

theorem SaddlePoint.unit_pos (h : SaddlePoint c z x) : 0 < slopeUnit c z x :=
  div_pos (Real.sqrt_pos.mpr h.spread_pos) (Nat.cast_pos.mpr c.hp)

theorem SaddlePoint.unit_sq (h : SaddlePoint c z x) :
    slopeUnit c z x^2 = slopeSpread c z x/(c.p:ℝ)^2 := by
  rw [slopeUnit,div_pow,Real.sq_sqrt h.spread_pos.le]

theorem SaddlePoint.unit_mul (h : SaddlePoint c z x) :
    slopeUnit c z x*(c.p:ℝ)*saddleScale c = waveSD c z x := by
  have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  change _ = saddleScale c*Real.sqrt (slopeSpread c z x)
  rw [slopeUnit,div_mul_cancel₀ _ hp.ne',mul_comm]

theorem SaddlePoint.gain_mul (h : SaddlePoint c z x) (t : ℝ) :
    slopeGain c z x*(waveSD c z x*t) = saddleScale c*(slopeBeta c z x*t) := by
  change slopeBeta c z x/Real.sqrt (slopeSpread c z x)*
    (saddleScale c*Real.sqrt (slopeSpread c z x)*t) = _
  have hs := Real.sqrt_pos.mpr h.spread_pos
  field_simp <;> ring

end Patterns.Weighted.AxisFlow
