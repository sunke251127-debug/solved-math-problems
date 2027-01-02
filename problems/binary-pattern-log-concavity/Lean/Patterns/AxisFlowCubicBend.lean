import Patterns.AxisFlowCubicOrdinary

/-!
# The second coefficient in the signed slope

Reinsert the step length into the dimensionless
quadratic coefficient. The drift correction is exactly
the mixed term of that polynomial.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem cubic_radial (hp : 0 < p) (x : ℝ) :
    cubicFree x = (p:ℝ)^3*(2*width p x-1/(p:ℝ))*radialFree (width p x) (1/(p:ℝ)) := by
  have he : 1+2*Density.geom x = (p:ℝ)*(2*width p x-1/(p:ℝ)) := by
    rw [mul_sub,mul_one_div,div_self (by positivity)]
    linarith only [radial_width hp x]
  rw [cubicFree,he,radial_free hp]
  ring

theorem SaddlePoint.cubic_bend (h : SaddlePoint c z x) :
    saddleTilt c.p x*(cubicFree x+Density.share c.p x z*cubicOrdinary c.p x z) =
      -slopeBend c z x := by
  have hp : 0 < c.p := c.hp
  have hd := h.loss
  rw [cubicOrdinary,cubicDrift,cubicTile,cubic_radial hp,radial_tile hp,
    slopeBend,radialQuadratic,radialLoss,radialMix,saddleTilt]
  field_simp
  ring

theorem SaddlePoint.cubic_tilt (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    |saddleTilt c.p x| * c.p ≤ 5/4 := by
  have hd := h.loss
  have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  have hh := (h.radial_width_bound hr hk).2
  rw [radialLoss,lt_div_iff₀ hp] at hh
  rw [saddleTilt,abs_div,abs_neg,abs_one,abs_of_pos (by positivity : 0 < 2*saddleLoss c.p x),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hh,hp]

end Patterns.Weighted.AxisFlow
