import Patterns.AxisFlowPivotEighteen
import Patterns.AxisFlowRowSecondInitial

/-!
# Thirteen actual widths left at the second cutoff

At weights above four, only the widths from five to seventeen
and scores from four on can obstruct the proposed sharp value.
The upper score and word length are still unrestricted.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem second_reference (hz : 0 ≤ z) : reference 2 1 z = (2-z)/3 := by
  rw [reference_one (P:=2) (by decide) hz]
  norm_num [scale,Ray.rate]
  <;> ring

theorem second_thirteen_iff (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, 5 ≤ c.p → c.p ≤ 17 → 4 ≤ c.k → 0 < c.row z c.k →
      (2-z)/3 ≤ c.gap z := by
  rw [second_five_up_iff hz,second_reference hz]
  constructor
  · exact fun h c hp hw hk hi => h c hp (by omega) hk (by omega) hi
  intro h c hp _ hk _ hi
  rcases le_or_gt c.p 17 with hw|hw
  · exact h c hp hw hk hi
  rw [← second_reference hz]
  exact (second_eighteen hw hz hi).le

theorem second_ray_iff : valid 2 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 4 < z → ∀ c : Center, 5 ≤ c.p → c.p ≤ 17 → 4 ≤ c.k →
      0 < c.row z c.k → (2-z)/3 ≤ c.gap z := by
  constructor
  · intro h z hz
    have hh : 0 ≤ z := by linarith
    exact (second_thirteen_iff hh).mp (by rw [h]; exact hh)
  intro h
  ext z
  constructor
  · exact fun hz => hz.1
  intro hz
  change 0 ≤ z at hz
  rcases le_or_gt z 4 with hw|hw
  · exact second_initial ⟨hz,hw⟩
  exact (second_thirteen_iff hz).mpr (h z hw)

end Patterns.Weighted.AxisFlow
