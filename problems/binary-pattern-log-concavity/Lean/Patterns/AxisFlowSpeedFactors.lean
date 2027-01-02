import Patterns.AxisFlowSpeedPositive

/-!
# Nonzero divisors at the minimizing length

Both shifted central counts are positive. Just one
strict reserve suffices for each direction, taken at
the lower neighboring score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

theorem back_factor_pos {s : LocalAxis.Side} (h : Point P K s z c)
    (hz : 0 < z) (hk : 2 ≤ c.k) : 0 < backFactor c z := by
  have hn := h.length
  have hh := (h.adjacent (n:=c.n-1) (by omega)).1
  have hx : 0 < backShift c z c.k := div_pos hh h.rows.2.1
  have ht (i : ℕ) : 0 ≤ backShift c z i :=
    lengthRatio_nn c (by omega : 1 ≤ c.n-1) i hz.le
  have hl : 0 < balanceAt c z (c.k-1) := by
    have hk' : 0 < c.k-1 := by omega
    exact lt_of_lt_of_le (by positivity) (reserve_mean hz h.rows.1).1
  exact factor_strict (f:=balanceAt c z) (q:=backShift c z) hl
    (balance_nonnegative hz h.rows.2.2) (ht _) hx (ht _)

theorem ahead_factor_pos {s : LocalAxis.Side} (h : Point P K s z c)
    (hz : 0 < z) (hp : 2 ≤ c.p) : 0 < aheadFactor c z := by
  have hh := (h.adjacent (n:=c.n+1) (by omega)).1
  have hx : 0 < aheadShift c z c.k := div_pos hh h.rows.2.1
  have ht (i : ℕ) : 0 ≤ aheadShift c z i :=
    lengthRatio_nn c (by omega : 1 ≤ c.n+1) i hz.le
  exact factor_strict (f:=spaceAt c z) (q:=aheadShift c z) (shorter_room hp hz h.rows)
    (reserve_mean hz h.rows.2.2).2 (ht _) hx (ht _)

end Patterns.Weighted.AxisFlow
