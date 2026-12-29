import Patterns.AxisFlowDelayPair

/-!
# The four remaining widths at the third starting width

Widths eight and nine now satisfy the same strict comparison
as all larger widths. The only remaining widths are four to seven.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem eight_strict (hp : 8 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    2/3-4*z/27 < c.gap z := by
  rcases le_or_gt c.p 9 with hu|hu
  · have he := from_ahead (by omega : 7 ≤ c.p) (eight_ahead hp hu) hk
    exact (sub_lt_sub_right (score_intercept (by omega : 2 ≤ c.k)) _).trans_le (gap he hz hi)
  exact Trio.ten_strict hu hk hz hi

theorem four_widths_iff : valid 3 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 1 < z → ∀ c : Center, 4 ≤ c.p → c.p ≤ 7 → 4 ≤ c.k →
      0 < c.row z c.k → 2/3-4*z/27 ≤ c.gap z := by
  rw [Trio.six_widths_iff]
  constructor
  · exact fun h z hz c hp hw => h z hz c hp (by omega)
  intro h z hz c hp _ hk hi
  rcases le_or_gt c.p 7 with hw|hw
  · exact h z hz c hp hw hk hi
  exact (eight_strict hw hk (zero_le_one.trans hz.le) hi).le

end SlotDelay

end Patterns.Weighted.AxisFlow
