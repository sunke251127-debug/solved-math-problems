import Patterns.PeakCertificate

/-! Only p = 37 through p = 74 need trial points. -/

noncomputable section
namespace Patterns.Density.Peak
open Real Barrier

theorem left : 1187300 < bound 36 := by
  unfold bound
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (show 0 ≤ correction (1/36) by norm_num [correction]) 7) (by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial,correction]

theorem right : 1187300 < bound 75 := by
  unfold bound
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (show 0 ≤ correction (1/75) by norm_num [correction]) 9) (by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial,correction]

theorem outside {p : ℕ} (hp : 14 ≤ p) (ho : p ≤ 36 ∨ 75 ≤ p) :
    DepthBound p 1187300 := by
  have hi : 0 < p := by omega
  have ht : 1187300 < bound p := by
    rcases ho with h|h
    · exact left.trans_le (decreasing (by positivity) (by exact_mod_cast h) (by norm_num))
    exact right.trans_le (Barrier.monotone (by norm_num) (by exact_mod_cast h))
  intro x z d hx h hz hd hl
  exact (mul_lt_mul_of_pos_right ht (exp_pos _)).trans (depth_bound hi hx h hz hd hl)

end Patterns.Density.Peak
