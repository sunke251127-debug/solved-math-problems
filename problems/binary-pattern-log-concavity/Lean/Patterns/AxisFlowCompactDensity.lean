import Patterns.AxisFlowRemoteExclusion

/-!
# A density floor for actual parameters through 54

Write the cost as half the parameter minus one.
A square controls the term containing the share and
its complement. The constant 26 is what sets the
upper endpoint of the parameter range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem compact_mixture (ha : 0 ≤ a) (hb : a ≤ 26) (he : 0 ≤ e) (hf : e ≤ 1) :
    2*(e*(1-e^2))*a^2 ≤ 13*(2+(1-e)*a)^2 := by
  have ht : e*(1-e^2) ≤ 2*(1-e) := by
    have hs := mul_nonneg (sq_nonneg (1-e)) (by positivity : 0 ≤ 2+e)
    linarith only [hs]
  have hw := mul_le_mul_of_nonneg_right hb (mul_nonneg (sub_nonneg.mpr hf) ha)
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg a),hw,sq_nonneg (2-(1-e)*a)]

theorem compact_density_bound (ha : 0 ≤ a) (hb : a ≤ 26) (he : 0 ≤ e) (hf : e ≤ 1)
    (hg : 0 ≤ g) (hm : 0 ≤ m) (hu : m ≤ g) (hv : v ≤ g*(1+g)) :
    2*(g*(1+g)+e*v+e*(1-e^2)*(a-m)^2) ≤
      13*(a+2+g-e*(a-m))^2 := by
  have hn : 0 ≤ 1-e^2 := sub_nonneg.mpr (pow_le_one₀ he hf)
  have ht : e*(1-e^2) ≤ 1 :=
    (mul_le_of_le_one_right he (sub_le_self _ (sq_nonneg _))).trans hf
  have hq : (a-m)^2 ≤ a^2+g^2 := by
    linarith only [mul_nonneg ha hm,pow_le_pow_left₀ hm hu 2]
  have hl := mul_le_mul_of_nonneg_left hq (mul_nonneg he hn)
  have hs : 2+(1-e)*a+g ≤ a+2+g-e*(a-m) := by linarith only [mul_nonneg he hm]
  have hd := mul_nonneg (sub_nonneg.mpr hf) ha
  have hx : e*v ≤ g*(1+g) :=
    (mul_le_mul_of_nonneg_left hv he).trans (mul_le_of_le_one_left (by positivity) hf)
  linarith only [hx,hl,mul_le_mul_of_nonneg_right ht (sq_nonneg g),
    compact_mixture ha hb he hf,pow_le_pow_left₀ (by linarith only [hd,hg]) hs 2,
    mul_nonneg hd hg,hg,sq_nonneg g]

end Patterns.Weighted.AxisFlow
