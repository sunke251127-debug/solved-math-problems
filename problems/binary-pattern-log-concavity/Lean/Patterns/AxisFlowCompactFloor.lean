import Patterns.AxisFlowCompactDensity

/-!
# A lower bound independent of the activity

For parameter one the cost is negative, so we
bound its square separately. The floor concerns
the density at every radius in the open unit interval.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem compact_single_bound (he : 0 ≤ e) (hf : e ≤ 1)
    (hg : 0 ≤ g) (hm : 0 ≤ m) (hu : m ≤ g) (hv : v ≤ g*(1+g)) :
    2*(g*(1+g)+e*v+e*(1-e^2)*(-1/2-m)^2) ≤
      13*(-1/2+2+g-e*(-1/2-m))^2 := by
  have ht : e*(1-e^2) ≤ 1 :=
    (mul_le_of_le_one_right he (sub_le_self _ (sq_nonneg _))).trans hf
  have hx : e*v ≤ g*(1+g) :=
    (mul_le_mul_of_nonneg_left hv he).trans (mul_le_of_le_one_left (by positivity) hf)
  have hs : 3/2+g ≤ -1/2+2+g-e*(-1/2-m) := by linarith only [he,mul_nonneg he hm]
  linarith only [hx,mul_le_mul_of_nonneg_right ht (sq_nonneg (-1/2-m)),
    pow_le_pow_left₀ (by positivity) hs 2,pow_le_pow_left₀ hm hu 2,hu,hg,sq_nonneg g]

theorem compact_density (hp : 0 < p) (hu : p ≤ 54) (hx : 0 < x) (ht : x < 1)
    (hz : 0 < z) : 2/13 ≤ Density.profile p x z := by
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx ht hz
  have hm := Density.mean_nonneg hp hx ht
  have hg := (Density.geom_pos hx ht).le
  have hv : Density.variance p x ≤ Density.geom x*(1+Density.geom x) :=
    bell_var_bound hp hx ht
  have hq : Density.mean p x ≤ Density.geom x := by
    unfold Density.mean
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
      (Density.geom_pos (pow_pos hx p) (pow_lt_one₀ hx.le ht hp.ne')).le)
  rw [Density.profile,div_le_div_iff₀ (by norm_num)
    (Density.spread_pos hp hx ht he hf),saddle_spread,fixedSpread,saddle_speed,saddleLoss,
    show (p:ℝ)/2+1 = Density.cost p+2 by unfold Density.cost; ring,
    mul_comm _ (13:ℝ)]
  rcases eq_or_ne p 1 with h|h
  · rw [show Density.cost p = -1/2 by rw [h]; norm_num [Density.cost]]
    exact compact_single_bound he.le hf.le hg hm hq hv
  have ha : 0 ≤ Density.cost p := by
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    unfold Density.cost
    linarith only [hp']
  have hb : Density.cost p ≤ 26 := by
    have hp' : (p:ℝ) ≤ 54 := by exact_mod_cast hu
    unfold Density.cost
    linarith only [hp']
  exact compact_density_bound ha hb he.le hf.le hg hm hq hv

end Patterns.Weighted.AxisFlow
