import Patterns.AxisFlowTransportMoveAll

/-!
# Only width five remains at the first cutoff

The same cubic estimate works for six, seven and eight.
In the first-cutoff test each of these widths is strict.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem six_gap (hp : 6 ≤ c.p) (hu : c.p ≤ 8) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : -(4/5*z) ≤ c.gap z := by
  exact move_gap (by omega) hu hk (six_budget hp hu hk (slot_range c).2.1) hz hi

theorem first_six_strict (hp : 6 ≤ c.p) (hu : c.p ≤ 8)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference 1 1 z < c.gap z := by
  exact first_move_strict (by omega) hu (fun hk => six_budget hp hu hk (slot_range c).2.1) hz hi

theorem first_width_five_iff (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, c.p=5 → FirstCheck c z → reference 1 1 z ≤ c.gap z := by
  rw [first_four_widths_iff hz]
  constructor
  · exact fun h c hp => h c (by omega) (by omega)
  intro cTest c hp hc h
  rcases eq_or_lt_of_le hp with he|he
  · exact cTest c he.symm h
  have hk := h.score
  have hi := ((c.three_iff hz (by omega)).mp h.supported).2.1
  exact (first_six_strict (by omega) hc hz hi).le

end Patterns.Weighted.AxisFlow
