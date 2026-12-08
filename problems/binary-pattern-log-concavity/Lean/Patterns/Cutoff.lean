import Patterns.Optimal
import Mathlib.Tactic.Linarith

namespace Patterns

/-- The first odd index not smaller than a positive cutoff. -/
def firstOddAtLeast (r : ℕ) : ℕ :=
  if r % 2 = 1 then r else r + 1

theorem firstOddAtLeast_pos (r : ℕ) (hr : 1 ≤ r) :
    1 ≤ firstOddAtLeast r := by
  unfold firstOddAtLeast
  split <;> omega

theorem firstOddAtLeast_odd (r : ℕ) :
    firstOddAtLeast r % 2 = 1 := by
  unfold firstOddAtLeast
  split <;> omega

theorem le_firstOddAtLeast (r : ℕ) :
    r ≤ firstOddAtLeast r := by
  unfold firstOddAtLeast
  split <;> omega

/-- Every odd index retained by a cutoff lies at or to the right of its first
odd index. -/
theorem firstOddAtLeast_le_of_odd {r k : ℕ}
    (hrk : r ≤ k) (hk : k % 2 = 1) :
    firstOddAtLeast r ≤ k := by
  unfold firstOddAtLeast
  split <;> omega

/-- A sequence which is nondecreasing along odd indices has its minimum on
the odd part of a truncated tail at the first retained odd index. -/
theorem odd_sequence_minimum_on_cutoff
    (score : ℕ → ℝ)
    (hstep : ∀ k, 1 ≤ k → k % 2 = 1 → score k ≤ score (k + 2))
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ k, r ≤ k → k % 2 = 1 →
      score (firstOddAtLeast r) ≤ score k := by
  let j := firstOddAtLeast r
  have hj : 1 ≤ j := firstOddAtLeast_pos r hr
  have hjodd : j % 2 = 1 := firstOddAtLeast_odd r
  have hjk : ∀ k, j ≤ k → k % 2 = 1 → score j ≤ score k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hjk hkodd
      by_cases heq : k = j
      · simpa [heq]
      · have hjk' : j ≤ k - 2 := by omega
        have hprevOdd : (k - 2) % 2 = 1 := by omega
        have hprev := ih (k - 2) (by omega) hjk' hprevOdd
        have hnext := hstep (k - 2) (by omega) hprevOdd
        have hidx : k - 2 + 2 = k := by omega
        rw [hidx] at hnext
        linarith
  intro k hrk hkodd
  exact hjk k (firstOddAtLeast_le_of_odd hrk hkodd) hkodd

/-- The first retained odd index is unchanged when an even cutoff is advanced
by one to the following odd integer. -/
theorem firstOddAtLeast_pair (r : ℕ) (hr : r % 2 = 0) :
    firstOddAtLeast r = firstOddAtLeast (r + 1) := by
  have hr' : (r + 1) % 2 = 1 := by omega
  unfold firstOddAtLeast
  simp [hr, hr']

end Patterns
