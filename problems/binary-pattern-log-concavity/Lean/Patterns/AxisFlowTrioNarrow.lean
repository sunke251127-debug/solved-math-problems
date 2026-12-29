import Patterns.AxisFlowTrioTen

/-!
# Six remaining widths in the third ray criterion

The lifted diagonal provides a strict margin over two thirds
independently of the activity once the score is at least four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length SevenMoment

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Trio

theorem ten_strict (hp : 10 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    2/3-4*z/27 < c.gap z := by
  apply lt_of_lt_of_le _ (ten_gap hp hk hz hi)
  apply sub_lt_sub_right
  rw [lt_div_iff₀ (by positivity)]
  have hs : (orderAt c:ℝ) ≤ c.k+1 := by
    obtain ⟨h,_,e⟩ := slot_range c
    exact_mod_cast (show orderAt c ≤ c.k+1 by omega)
  linarith only [hs,show 4 ≤ (c.k:ℝ) by exact_mod_cast hk]

theorem six_widths_iff : valid 3 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 1 < z → ∀ c : Center, 4 ≤ c.p → c.p ≤ 9 → 4 ≤ c.k →
      0 < c.row z c.k → 2/3-4*z/27 ≤ c.gap z := by
  rw [third_ray_iff]
  constructor
  · exact fun h z hz c hp hw => h z hz c hp (by omega)
  intro h z hz c hp _ hk hi
  rcases le_or_gt c.p 9 with hw|hw
  · exact h z hz c hp hw hk hi
  exact (ten_strict hw hk (zero_le_one.trans hz.le) hi).le

end Trio

end Patterns.Weighted.AxisFlow
