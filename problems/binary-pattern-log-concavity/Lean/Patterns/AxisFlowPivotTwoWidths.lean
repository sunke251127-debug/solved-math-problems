import Patterns.AxisFlowPivotSevenPay
import Patterns.AxisFlowPivotRemaining

/-!
# Only widths five and six remain at the second cutoff

The comparison is strict for every positive finite center
from width seven. Scores below four at the two remaining
widths were already settled.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem second_seven (hp : 7 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := by
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one (by decide) ⟨by omega,c.hk⟩ hk hz hi
  exact (lift_seven hp hk).strict (by decide) (by omega) (by norm_num)
    (by norm_num [Ray.rate]) hz hi

theorem second_two_widths (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, (c.p=5 ∨ c.p=6) → 4 ≤ c.k → 0 < c.row z c.k →
      (2-z)/3 ≤ c.gap z := by
  rw [second_thirteen_iff hz]
  constructor
  · exact fun h c hp hk hi => h c (by omega) (by omega) hk hi
  intro h c hp _ hk hi
  rcases le_or_gt 7 c.p with hw|hw
  · rw [← second_reference hz]
    exact (second_seven hw hz hi).le
  exact h c (by omega) hk hi

theorem second_pair_ray_iff : valid 2 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 4 < z → ∀ c : Center, (c.p=5 ∨ c.p=6) → 4 ≤ c.k →
      0 < c.row z c.k → (2-z)/3 ≤ c.gap z := by
  constructor
  · intro h z hz
    have hh : 0 ≤ z := by linarith
    exact (second_two_widths hh).mp (by rw [h]; exact hh)
  intro h
  ext z
  constructor
  · exact fun hz => hz.1
  intro hz
  change 0 ≤ z at hz
  rcases le_or_gt z 4 with hw|hw
  · exact second_initial ⟨hz,hw⟩
  exact (second_two_widths hz).mpr (h z hw)

end Patterns.Weighted.AxisFlow
