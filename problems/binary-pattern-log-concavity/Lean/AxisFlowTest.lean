import Patterns.AxisFlowAll

/-! Shorter-length identities, including a zero weight and a one-step sum. -/

noncomputable section
open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.AxisFlow Finset

variable (c : Center) (i : ℕ) {z : ℝ}

example : 0 ≤ total c i 0 := total_nn c i le_rfl

example (hz : 0 < z) (hn : c.n ≤ c.p) : AxisBand.mean c (i+1) z = 0 := by
  rw [← mean_sum c _ hz,steps,Nat.div_eq_of_lt (by have := c.hn; omega),sum_range_zero]

example (hz : 0 < z) (h : steps c = 1) :
    AxisBand.mean c (i+1) z = share c 0 i z := by
  rw [← mean_sum c _ hz,h,sum_range_one]

example (hz : 0 < z) (hk : 2 ≤ c.k) (h : AxisBand.Supported c z) :
    HasDerivAt c.gap
      (-(AxisBand.multiple c z * ∑ l ∈ range (steps c), increment c l z) / z) z :=
  gap_derivative hk hz h
