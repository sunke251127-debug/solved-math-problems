import Patterns.AxisFlowSevenPay

/-!
# Three widths remain for the third starting width

The strict bound now applies to every width at least seven.
The exact criterion keeps widths four through six.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem seven_strict (hp : 7 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    2/3-4*z/27 < c.gap z := by
  rcases eq_or_lt_of_le hp with he|he
  · have ha : SlotDelay.Ahead c.p := he ▸ ahead
    have hh := SlotDelay.from_ahead hp ha hk
    exact (sub_lt_sub_right (score_intercept (by omega : 2 ≤ c.k)) _).trans_le
      (SlotDelay.gap hh hz hi)
  exact SlotDelay.eight_strict he hk hz hi

theorem three_widths_iff : valid 3 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 1 < z → ∀ c : Center, 4 ≤ c.p → c.p ≤ 6 → 4 ≤ c.k →
      0 < c.row z c.k → 2/3-4*z/27 ≤ c.gap z := by
  rw [SlotDelay.four_widths_iff]
  constructor
  · exact fun h z hz c hp hw => h z hz c hp (by omega)
  intro h z hz c hp _ hk hi
  rcases le_or_gt c.p 6 with hw|hw
  · exact h z hz c hp hw hk hi
  exact (seven_strict hw hk (zero_le_one.trans hz.le) hi).le

end Seven

end Patterns.Weighted.AxisFlow
