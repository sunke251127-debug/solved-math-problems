import Patterns.AxisFlowPathLineInitial

/-!
# The exact remainder for the third ray

At width four the score is restricted to eleven integers. At width five only activities above five remain.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

def Four : Prop :=
  ∀ z : ℝ, 28/5 < z → z < 29 → ∀ c : Center, c.p=4 → 4 ≤ c.k → c.k ≤ 14 →
    0 < c.row z c.k → 2/3-4*z/27 ≤ c.gap z

def Five : Prop :=
  ∀ z : ℝ, 5 < z → ∀ c : Center, c.p=5 → 4 ≤ c.k →
    0 < c.row z c.k → 2/3-4*z/27 ≤ c.gap z

theorem remaining : valid 3 1 = Set.Ici 0 ↔ Four ∧ Five := by
  rw [SixSpread.two_widths_iff]
  constructor
  · intro h
    constructor
    · intro z hz _ c hp hk _ hi
      exact h z (by linarith only [hz]) c hp.ge (by omega) hk hi
    intro z hz c hp hk hi
    exact h z (by linarith only [hz]) c (by omega) hp.le hk hi
  rintro ⟨ha,hb⟩ z hz c hp hw hk hi
  rcases hp.eq_or_lt with he|he
  · rcases le_or_gt z (28/5) with hu|hu
    · exact (four he.symm hk hz.le hu hi).le
    rcases lt_or_ge z 29 with hv|hv
    · rcases le_or_gt c.k 14 with hl|hl
      · exact ha z hu hv c he.symm hk hl hi
      exact (four_tail he.symm hk hu.le (.inl hl) hi).le
    exact (four_tail he.symm hk hu.le (.inr hv) hi).le
  rcases le_or_gt z 5 with hu|hu
  · exact (five (by omega) hk hz.le hu hi).le
  exact hb z hu c (by omega) hk hi

end PathLine

end Patterns.Weighted.AxisFlow
