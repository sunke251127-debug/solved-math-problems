import Patterns.AxisFlowTailLinear

/-!
# One ratio estimate from width four

The multiplicative cost is sixteen at width four
and from width six onwards. A common bound also
covers the exceptional cost at width five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem strip_ratio (hp : 1 ≤ P) (hw : P ≤ c.p)
    (hl : 4 ≤ c.p) (hk : 1000000000 ≤ c.k) (hz : 0 ≤ z) :
    c.row z (c.k-1)*c.row z (c.k+1)/c.row z c.k^2 ≤
      stripCost c.p*(174+19/10*(z/(P:ℝ)^2/(c.k:ℝ)^2)) := by
  have hs := strip_product hl hk hz
  rw [div_mul_eq_mul_div,mul_div_assoc] at hs
  have ht := short_quotient (A:=c.row z (c.k-1)*c.row z (c.k+1)/stripCost c.p)
    (B:=c.row z c.k) hp hw c.hk hz hs
  have he : 0 < stripCost c.p := lt_of_lt_of_le (by norm_num) (strip_min _)
  rw [div_right_comm,div_le_iff₀ he] at ht
  rwa [mul_comm (stripCost _)]

theorem strip_gap (hp : 1 ≤ P) (hw : P ≤ c.p)
    (hl : 4 ≤ c.p) (hk : 1000000000 ≤ c.k) (hz : 0 ≤ z) :
    ((c.k:ℝ)+1)*(1-(1740000000+19000000*(z/(P:ℝ)^2/(c.k:ℝ)^2))) ≤ c.gap z := by
  unfold Center.gap
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left _ 1
  apply (strip_ratio hp hw hl hk hz).trans
  have hh : stripCost c.p ≤ 10000000 := by unfold stripCost; split <;> norm_num
  apply le_trans (mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 174+19/10*(z/(P:ℝ)^2/(c.k:ℝ)^2) by positivity))
  exact le_of_eq (by ring)

end Patterns.Weighted.AxisFlow
