import Patterns.AxisFlowPivotSixLift

/-!
# A single remaining width at the second cutoff

For the second cutoff the comparison at width five alone
now determines the whole half-line. Only weights above four
and scores from four on need to be tested.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem second_five_only (hz : 0 ≤ z) : z ∈ valid 2 1 ↔
    ∀ c : Center, c.p=5 → 4 ≤ c.k → 0 < c.row z c.k → (2-z)/3 ≤ c.gap z := by
  rw [second_two_widths hz]
  constructor
  · exact fun h c hp => h c (.inl hp)
  intro h c hp hk hi
  rcases hp with he|he
  · exact h c he hk hi
  rw [← second_reference hz]
  exact (second_six he.ge hz hi).le

theorem second_five_ray_iff : valid 2 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 4 < z → ∀ c : Center, c.p=5 → 4 ≤ c.k →
      0 < c.row z c.k → (2-z)/3 ≤ c.gap z := by
  rw [second_pair_ray_iff]
  constructor
  · exact fun h z hz c hp => h z hz c (.inl hp)
  intro h z hz c hp hk hi
  rcases hp with he|he
  · exact h z hz c he hk hi
  have hh : 0 ≤ z := by linarith
  rw [← second_reference hh]
  exact (second_six he.ge hh hi).le

end Patterns.Weighted.AxisFlow
