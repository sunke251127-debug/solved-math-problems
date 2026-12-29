import Patterns.AxisFlowTrioWords

/-!
# A bounded range of widths for the third ray

The previous estimate settles the lowest admissible width.
The general wide-center theorem suffices from width sixty onward.
No upper bound on the length or score is imposed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv RowNewton

variable {p k r s i j n a b t u d K P : ℕ} {e : Bool} {Z z x y w A B C M L D : ℝ}
  {m : Model Z} {c : Center}

namespace Trio

theorem reference_line (hz : 0 ≤ z) : reference 3 1 z = 2/3-4*z/27 := by
  rw [reference_one (P:=3) (by decide) hz]
  norm_num [scale,Ray.rate]
  <;> ring

theorem third_ray_iff : valid 3 1 = Set.Ici 0 ↔
    ∀ z : ℝ, 1 < z → ∀ c : Center, 4 ≤ c.p → c.p ≤ 59 → 4 ≤ c.k →
      0 < c.row z c.k → 2/3-4*z/27 ≤ c.gap z := by
  constructor
  · intro h z hz c hp _ _ hi
    have hz' := zero_le_one.trans hz.le
    rw [← reference_line hz']
    exact (valid_iff (by decide) le_rfl hz').mp (by rw [h]; exact hz') c ⟨by omega,c.hk⟩ hi
  intro h
  ext z
  constructor
  · exact fun hz => hz.1
  intro hz
  change 0 ≤ z at hz
  apply (valid_iff (by decide) le_rfl hz).mpr
  intro c hc hi
  have hp : 3 ≤ c.p := hc.1
  rcases le_or_gt z 1 with hu|hu
  · exact (unit_strict (by decide) le_rfl ⟨hz,hu⟩ c hc hi).le
  rcases le_or_gt c.k 3 with hk|hk
  · exact (low_one (by decide) hc hk hz hi).le
  rcases hp.eq_or_lt with hw|hw
  · exact (strict hw.symm hz hi).le
  rcases le_or_gt c.p 59 with hl|hl
  · rw [reference_line hz]
    exact h z hu c hw hl hk hi
  exact (wide_one (by decide) hc (by omega)
    (le_trans (show 384*3^2 ≤ 59^2 by decide)
      (Nat.pow_le_pow_left (by omega) 2)) hz hi).le

end Trio

end Patterns.Weighted.AxisFlow
