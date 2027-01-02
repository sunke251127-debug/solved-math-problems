import Patterns.AxisFlowKernel

/-!
# A marked ordinary tile has nonnegative weight

Of r score units, twice the number of double tiles are
unavailable. Marking any of the others gives a second
positive recurrence, with no sign conditions beyond z ≥ 0.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {z : ℝ}

theorem singles_zero (p n s a : ℕ) (z : ℝ) :
    singles p n s 0 a z = 0 := by simp [singles,marked]

theorem singles_one (p n s a : ℕ) (z : ℝ) :
    singles p n s 1 a z = main p n s 1 a z := by simp [singles,marked]

theorem singles_step (p n s j a : ℕ) (z : ℝ) :
    singles p n s (j+2) a z =
      (∑ i ∈ range p, (singles p n s (j+1) (a+i+1) z + main p n s (j+1) (a+i+1) z)) +
      z * singles p n s j (a+p) z := by
  unfold singles
  rw [main,marked,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
  push_cast
  ring

theorem singles_nn (p n s r a : ℕ) (hz : 0 ≤ z) : 0 ≤ singles p n s r a z := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => rw [singles_zero]
    | 1 => rw [singles_one]; exact main_nn _ _ _ _ _ hz
    | j+2 =>
      rw [singles_step]
      exact add_nonneg (sum_nonneg fun _ _ =>
        add_nonneg (ih (j+1) (by omega) _) (main_nn _ _ _ _ _ hz))
        (mul_nonneg hz (ih j (by omega) _))

end Patterns.Weighted.AxisFlow
