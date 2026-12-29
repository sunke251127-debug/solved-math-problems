import Patterns.AxisFlowPivotScale

/-!
# The remaining widths at the second starting width

At minimum score one, width forty-one suffices for every score.
From score sixteen it is enough to have width twenty-six.
Scores one through three are already strict throughout.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem second_width (hp : 41 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := by
  apply wide_one (by decide) ⟨by omega,c.hk⟩ (by omega) _ hz hi
  exact le_trans (by decide : 384*2^2 ≤ (40:ℕ)^2)
    (Nat.pow_le_pow_left (by omega) 2)

theorem second_tall (hp : 26 ≤ c.p) (hk : 16 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := by
  apply tall_one (by decide) (by omega) hk _ hz hi
  exact le_trans (by decide : 150*2^2 ≤ (25:ℕ)^2)
    (Nat.pow_le_pow_left (by omega) 2)

theorem second_widths_iff (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, 2 ≤ c.p → c.p ≤ 40 → 4 ≤ c.k → (26 ≤ c.p → c.k ≤ 15) →
      0 < c.row z c.k → reference 2 1 z ≤ c.gap z := by
  rw [valid_iff (by decide) le_rfl hz]
  constructor
  · exact fun h c hp _ _ _ => h c ⟨hp,c.hk⟩
  intro h c hc hi
  rcases le_or_gt c.p 40 with hp|hp
  · rcases le_or_gt c.k 3 with hk|hk
    · exact (low_one (by decide) hc hk hz hi).le
    by_cases hh : 26 ≤ c.p → c.k ≤ 15
    · exact h c hc.1 hp hk hh hi
    push Not at hh
    exact (second_tall hh.1 hh.2 hz hi).le
  exact (second_width hp hz hi).le

end Patterns.Weighted.AxisFlow
