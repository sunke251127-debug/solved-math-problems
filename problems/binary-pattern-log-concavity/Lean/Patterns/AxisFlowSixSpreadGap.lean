import Patterns.AxisFlowSixSpreadBalance

/-!
# Width six leaves just two widths for the third ray

The spread term has nonpositive weighted sum by ultra log-concavity. The remaining slot charge gives the required slope.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem gap (hp : c.p=6) (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    ((c.k:ℝ)+1)/((orderAt c:ℝ)+1)-4*z/27 ≤ c.gap z := by
  have hs := lift_order_pos c
  obtain ⟨_,hl,hu⟩ := slot_range c
  have hb := balance (G:=mean c) fun _ _ hij => center hp hk hij
  have hc := (all_hit_ulc c).plain_credit (hit_nn c c.k) (center_hit_tail c)
    (by omega : slotsAt c < c.k+2) (fun i => weight_nn c.k (mean c i) i)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hi)
  rw [Center.gap,mul_assoc,sub_mul 1,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')]
  apply le_of_mul_le_mul_left _ (score_lift_pos hs)
  linarith only [hb.row hc hz,congrArg (fun u : ℝ => u*c.row z c.k^2)
    (score_lift_constant hs c.k)]

theorem six_strict (hp : 6 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    2/3-4*z/27 < c.gap z := by
  rcases eq_or_lt_of_le hp with he|he
  · exact (sub_lt_sub_right (score_intercept (by omega : 2 ≤ c.k)) _).trans_le
      (gap he.symm hk hz hi)
  exact Seven.seven_strict he hk hz hi

theorem two_widths_iff : valid 3 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 1 < z → ∀ c : Center, 4 ≤ c.p → c.p ≤ 5 → 4 ≤ c.k →
      0 < c.row z c.k → 2/3-4*z/27 ≤ c.gap z := by
  rw [Seven.three_widths_iff]
  constructor
  · exact fun h z hz c hp hw => h z hz c hp (by omega)
  intro h z hz c hp _ hk hi
  rcases le_or_gt c.p 5 with hw|hw
  · exact h z hz c hp hw hk hi
  exact (six_strict hw hk (zero_le_one.trans hz.le) hi).le

end SixSpread

end Patterns.Weighted.AxisFlow
