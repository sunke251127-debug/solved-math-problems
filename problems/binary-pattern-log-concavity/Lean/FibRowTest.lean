import Patterns

/-! Regression checks for the original, unweighted count. -/

open Patterns Patterns.FibRow

example : Winner 3 1 1 := by
  have hv := original_row 3 1 (by decide) (by decide) (by decide) (by decide)
  rwa [show (if 1%2=1 ∨ 3 < switchLength 1 then 1 else 1+1) = 1 by decide +kernel] at hv

example : Winner 25 2 2 := by
  have hv := original_row 25 2 (by decide) (by decide) (by decide) (by decide)
  rwa [show (if 2%2=1 ∨ 25 < switchLength 2 then 2 else 2+1) = 2 by decide +kernel] at hv

example : Winner 26 2 3 := by
  have hv := original_row 26 2 (by decide) (by decide) (by decide) (by decide)
  rwa [show (if 2%2=1 ∨ 26 < switchLength 2 then 2 else 2+1) = 3 by decide +kernel] at hv

example : Winner 76 4 4 := by
  have hv := original_row 76 4 (by decide) (by decide) (by decide) (by decide)
  rwa [show (if 4%2=1 ∨ 76 < switchLength 4 then 4 else 4+1) = 4 by decide +kernel] at hv

example : Winner 77 4 5 := by
  have hv := original_row 77 4 (by decide) (by decide) (by decide) (by decide)
  rwa [show (if 4%2=1 ∨ 77 < switchLength 4 then 4 else 4+1) = 5 by decide +kernel] at hv

example : Winner 9339 10 11 := by
  have hv := original_row 9339 10 (by decide) (by decide) (by decide) (by decide)
  rwa [show (if 10%2=1 ∨ 9339 < switchLength 10 then 10 else 10+1) = 11 by decide +kernel] at hv

example (k : ℕ) (hk : 11 < k) (hs : k ≤ (2*9339-2)/3) :
    scaledGap 9339 11 < scaledGap 9339 k :=
  odd_wins 9339 11 k (by decide) (by decide) le_rfl hk hs

-- Evaluation of the arithmetic expression above the proved Lean cutoff.
example : switchLength 12 = 53643 := by decide +kernel
example : switchLength 20 = 71720697 := by decide +kernel
