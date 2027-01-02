import Patterns.AxisFlowGeoVariance

/-!
# Lower distance for a truncated geometric step

Use the smaller of two upper estimates on the loss
from the midpoint. One follows from nonnegative
variance. The other uses the rational mean bracket.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ}

theorem short_radius (hl : 205/1000 ≤ x) (hu : x ≤ 31/100) :
    1/4 ≤ (1/2-2/3*x)^2+2*(x-17/1000)*(1/2-2/3*x) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu]

theorem long_radius (hl : 31/100 ≤ x) (hu : x ≤ 23/50) :
    1 ≤ 12*(x-17/1000)*(1/2-2/3*x) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu]

theorem GeometricBand.distance (h : GeometricBand u t v w)
    (hl : 205/1000 ≤ x) (hu : x ≤ 23/50) (ht : x-17/1000 ≤ t) :
    v ≤ 1/2-2/3*x := by
  have hx : 0 < x-17/1000 := by linarith only [hl]
  have hy : 0 ≤ 1/2-2/3*x := by linarith only [hu]
  have hf := mul_le_mul_of_nonneg_right ht h.loss
  rcases le_total x (31/100) with ha|ha
  · by_contra! hh
    linarith only [short_radius hl ha,pow_le_pow_left₀ hy hh.le 2,
      mul_lt_mul_of_pos_left hh hx,hf,h.eq,h.nn,sq_nonneg u]
  apply le_of_mul_le_mul_left _ hx
  linarith only [h.coarse.2,long_radius ha hu,hf]

theorem radius_mean (hp : 55 ≤ p) (hq : 0 < q) (hu : q < 1)
    (hl : 205/1000*p ≤ T) (hr : T ≤ 23/50*p)
    (ht : T/(p:ℝ)-17/1000 ≤ timeScale p q) :
    2/3*T ≤ 1+mean p q := by
  have hp' : 0 < p := by omega
  have hp₀ : 0 < (p:ℝ) := by positivity
  have hd := mul_le_mul_of_nonneg_left ((geometric_band hp hq hu).distance
    ((le_div_iff₀ hp₀).mpr hl) ((div_le_iff₀ hp₀).mpr hr) ht) hp₀.le
  rw [midLoss_eq hp' hq hu,mul_sub,mul_left_comm (p:ℝ) (2/3),mul_div_cancel₀ _ hp₀.ne'] at hd
  linarith only [hd]

end Patterns.Weighted.AxisFlow
