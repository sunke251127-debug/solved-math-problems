import Patterns.AxisFlowGrowthPower
import Patterns.AxisFlowContraction

/-!
# An upper bound for a product of small increments

Subdivide an increment into 64 steps. The elementary
power difference controls the reciprocal product
and suffices for the two constants in the transfer.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p : ℕ} {x c : ℝ}

theorem power_upper (hx : 0 ≤ x) (hp : 1 ≤ p)
    (hc : 0 < c) (hh : p*x ≤ 64*(1-c)) :
    (1+x)^p ≤ (1/c)^64 := by
  have ha : 0 ≤ 1-x/64 := by
    have h : (1:ℝ) ≤ p := by exact_mod_cast hp
    linarith only [hh,hc,le_mul_of_one_le_left hx h]
  have hb := power_difference p ha (show 1-x/64 ≤ 1 by linarith)
  have hl : c ≤ (1-x/64)^p := by linarith only [hh,hb]
  have hu : (1+x/64)^p ≤ 1/c := by
    rw [le_div_iff₀ hc]
    apply le_trans (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) ha) (by nlinarith [sq_nonneg x])
  have ht : 1+x ≤ (1+x/64)^64 := by
    have he := tangent_product (by norm_num : (0:ℝ) ≤ 1)
      (show 0 ≤ 1+x/64 by positivity) 63
    norm_num at he
    linarith only [he]
  apply le_trans (pow_le_pow_left₀ (by positivity) ht p)
  rw [← pow_mul,mul_comm 64 p,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hu _

theorem cost_25 (hx : 0 ≤ x) (hp : 1 ≤ p) (hh : 8*p*x ≤ 25) :
    (1+x)^p ≤ 25 := by
  apply le_trans (power_upper hx hp (by norm_num : (0:ℝ) < 487/512) (by linarith))
  norm_num

theorem cost_10 (hx : 0 ≤ x) (hp : 1 ≤ p) (hh : 8*p*x ≤ 17) :
    (1+x)^p ≤ 10 := by
  apply le_trans (power_upper hx hp (by norm_num : (0:ℝ) < 495/512) (by linarith))
  norm_num

end Patterns.Weighted.AxisFlow
