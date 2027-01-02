import Patterns.AxisFlowGeoUnits

/-!
# Upper bounds for the single-step variance

The rational lower bound on the displacement
gives the variance at the uniform law as a ceiling
throughout the required range of time scales.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {p i j s a n : ℕ} {P T u v w x y z q d r t g M : ℝ}

theorem variance_price (ht : 9/40 ≤ t) (ha : 99/100 ≤ x) (_hd : 0 ≤ d)
    (hl : x*t ≤ (12*t^2+1/5)*d) : x/6 ≤ d^2+2*t*d := by
  have hx : 0 < x := by linarith
  have ht' : 0 ≤ t := by linarith
  have hh : 0 ≤ 6*x*t^2-1/5*(12*t^2+1/5) := by
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg t),
      pow_le_pow_left₀ (by norm_num) ht 2]
  apply le_of_mul_le_mul_left _ (show 0 < (12*t^2+1/5)^2 by positivity)
  linarith only [mul_nonneg hx.le hh,pow_le_pow_left₀ (by positivity) hl 2,
    mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ t*(12*t^2+1/5))]

theorem GeometricBand.ceiling (h : GeometricBand g t d w) (ht : 9/40 ≤ t) :
    w ≤ 1/12 := by
  have ha : 99/100 ≤ 1-g^2 := by linarith only [pow_le_pow_left₀ h.mesh h.width 2]
  have hl : (1-g^2)*t ≤ (12*t^2+1/5)*d := by
    linarith only [h.lo,mul_nonneg (sq_nonneg g) h.loss]
  linarith only [variance_price ht ha h.loss hl,h.eq,sq_nonneg g]

theorem GeometricBand.half (h : GeometricBand g t d w) : d ≤ 1/2 := by
  have hh : d^2 ≤ 1/4 := by
    linarith only [h.eq,h.nn,sq_nonneg g,mul_nonneg h.time.le h.loss]
  nlinarith only [hh,sq_nonneg (d-1/2)]

theorem GeometricBand.late (h : GeometricBand g t d w) (ht : 17/40 ≤ t) :
    2*(d-g/2)^2 ≤ 1/12 := by
  have hd : d ≤ 1/5 := by
    linarith only [h.coarse.2,mul_le_mul_of_nonneg_right ht h.loss,h.loss]
  have hh : |d-g/2| ≤ 1/5 := by
    rw [abs_le]
    constructor <;> linarith only [hd,h.loss,h.mesh,h.width]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hu
  linarith only [hu]

end Patterns.Weighted.AxisFlow
