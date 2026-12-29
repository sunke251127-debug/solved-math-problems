import Patterns.AxisFlowTransportFiveStart

/-!
# All lengths at width five

The initial cubic, the three-shift bound, and the constant
long-length estimate now cover every permitted slot and length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_cost (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ k) (t : ℕ) :
    FiveCost (((k:ℝ)+1)*(q+1)) (prevRate 5 s q t) t := by
  by_cases ht : t=0
  · subst t
    rw [Nat.cast_zero]
    exact five_start_cost hk hs hq hr
  by_cases hl : t+3 ≤ s+q
  · exact five_short_cost hk hs hq hr (by omega) hl
  exact five_long_cost hk hs hq hr (by omega)

theorem five_budget (hk : 4 ≤ k) (hs : k ≤ s) : MoveBudget 5 k s (4/5) := by
  intro q t hq hr
  exact move_test (by decide) (five_cost_test (five_cost hk hs hq hr t))

theorem five_gap (hp : c.p=5) (hk : 4 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(4/5*z) ≤ c.gap z := by
  apply move_gap (by omega) (by omega) hk _ hz hi
  rw [hp]
  exact five_budget hk (slot_range c).2.1

theorem first_five_strict (hp : c.p=5) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := by
  apply first_move_strict (by omega) (by omega) _ hz hi
  intro hk
  rw [hp]
  exact five_budget hk (slot_range c).2.1

end Patterns.Weighted.AxisFlow
