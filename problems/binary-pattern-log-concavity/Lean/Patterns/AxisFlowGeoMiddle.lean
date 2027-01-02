import Patterns.AxisFlowGeoVariance

/-!
# Two polynomial inequalities on the central time interval

Use the two distances to the endpoints.
All coefficients are nonnegative after expansion.
The first inequality pays the linear term and the
second absorbs the change of lattice midpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {p i j s a n : ℕ} {P T u v w x y z q d r t g M : ℝ}

theorem central_poly (ht : 9/40 ≤ t) (hu : t ≤ 17/40) :
    (9996/10000*t)^2+251/1000*(12*t^2+1/5)^2 ≤
      (2*t+732/1000)*(9996/10000*t)*(12*t^2+1/5) := by
  let x := t-9/40
  let y := 17/40-t
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  have hy : 0 ≤ y := sub_nonneg.mpr hu
  have hh : 0 ≤ 38022619*x^4 + 874457332*x^3*y + 883034682*x^2*y^2 +
      245238532*x*y^3 + 4180963*y^4 := by positivity
  unfold x y at hh
  linarith only [hh]

theorem central_loss (ht : 9/40 ≤ t) (hu : t ≤ 17/40) :
    179/1000*(12*t^2+1/5) ≤ 9996/10000*t := by
  have hl := sub_nonneg.mpr ht
  have hr := sub_nonneg.mpr hu
  have hh : 0 ≤ 10475*(t-9/40)^2 + 1673350*(t-9/40)*(17/40-t) +
      803675*(17/40-t)^2 := by positivity
  linarith only [hh]

theorem central_budget (ht : 9/40 ≤ t) (hu : t ≤ 17/40)
    (hl : 9996/10000*t ≤ (12*t^2+1/5)*d) (hd : d ≤ 1/2) :
    d^2+251/1000 ≤ (2*t+732/1000)*d := by
  have hm : 0 < 12*t^2+1/5 := by positivity
  have ha : 0 ≤ (2*t+732/1000)*(12*t^2+1/5) - (12*t^2+1/5)*d - 9996/10000*t :=
    by linarith only [mul_le_mul_of_nonneg_left (by linarith only [ht,hd] :
      2*d ≤ 2*t+732/1000) hm.le,hl]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  linarith only [central_poly ht hu,mul_nonneg (sub_nonneg.mpr hl) ha]

theorem GeometricBand.early (h : GeometricBand g t d w) (ht : 9/40 ≤ t) (hu : t ≤ 17/40) :
    w+2*(d-g/2)^2 ≤ 732/1000*(d-g/2) := by
  have hd := le_of_mul_le_mul_right (by
    linarith only [central_loss ht hu,h.coarse.1] : 179/1000*(12*t^2+1/5) ≤ d*(12*t^2+1/5))
    (by positivity)
  linarith only [h.eq,central_budget ht hu h.coarse.1 h.half,
    mul_le_mul_of_nonneg_left hd h.mesh,h.width,pow_le_pow_left₀ h.mesh h.width 2]

end Patterns.Weighted.AxisFlow
