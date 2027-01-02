import Patterns.AxisFlowPivotWider
import Patterns.AxisFlowPivotScale

/-!
# All scores and weights from actual width eighteen

Scores up to three follow from the existing low-score result.
For larger scores the intercept exceeds two thirds.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem second_eighteen (hp : 18 ≤ c.p) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 2 1 z < c.gap z := by
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one (by decide) ⟨by omega,c.hk⟩ hk hz hi
  exact (lift_eighteen hp hk).strict (by decide) (by omega) (by norm_num)
    (by norm_num [Ray.rate]) hz hi

end Patterns.Weighted.AxisFlow
