import Patterns.HermiteOrdinary
import Patterns.HermiteBoundary
import Patterns.HermiteCompare

/-! Uniform lower estimates in the two exceptional parities. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

theorem plain_tail (m : ℕ) (hm : 3 ≤ m) : positiveTail (plain m) :=
  fun i => plain_coeff i m hm

theorem adjusted_tail (m : ℕ) (hm : 3 ≤ m) : positiveTail (adjusted m) :=
  fun i => adjusted_coeff i m hm

theorem plain_far (r : ℕ) : 0 < (plain (2*r+9)).eval (62/125) := by
  apply lt_of_lt_of_le _ (eval_lower (plain_tail _ (by omega : 3 ≤ 2*r+9)) 3
    (by norm_num : (0:ℝ) ≤ 62/125))
  norm_num [Finset.sum_range_succ]
  rw [bulk_low_0,bulk_low_1,bulk_low_2,bulk_low_3]
  ring_nf
  have := unit_pos (6+r)
  positivity

set_option maxHeartbeats 1000000 in
theorem adjusted_far (r : ℕ) : 0 < (adjusted (2*r+22)).eval (61/160) := by
  apply lt_of_lt_of_le _ (eval_lower (adjusted_tail _ (by omega : 3 ≤ 2*r+22)) 5
    (by norm_num : (0:ℝ) ≤ 61/160))
  norm_num [Finset.sum_range_succ]
  rw [edge_low_0,edge_low_1,edge_low_2,edge_low_3,edge_low_4,edge_low_5]
  ring_nf
  have := unit_pos (12+r)
  positivity

end Patterns.Hermite
