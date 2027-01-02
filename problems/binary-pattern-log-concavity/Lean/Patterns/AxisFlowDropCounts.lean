import Patterns.AxisFlowLeftCounts

/-!
# The cost of removing a lower dimer

Move one dimer into the ordinary-tile count in
the placement factor. Two additional ordinary
tiles can only increase this factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p q w s k t v i j : ℕ}

theorem placements_increasing (i : ℕ) : Monotone (fun q => placements q i) := by
  apply monotone_nat_of_le_succ
  intro q
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)+1 by positivity)
  change ((q:ℝ)+1)*placements q i ≤ ((q:ℝ)+1)*placements (q+1) i
  rw [placements_next]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    (placements_pos _ _).le

theorem drop_counts (hq : q ≤ w) (hr : w+j+1 ≤ 2*k) (i : ℕ) :
    placements q (i+1)*placements (w+1) j ≤
    2*(k:ℝ)*(placements (q+3) i*placements w j) := by
  have hl : placements q (i+1) ≤ ((w:ℝ)+1)*placements (q+3) i := by
    apply le_trans (le_mul_of_one_le_left (placements_pos _ _).le
      (by linarith [Nat.cast_nonneg (α:=ℝ) i] : (1:ℝ) ≤ i+1))
    rw [← placements_exchange]
    exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right hq 1)
      (placements_increasing i (by omega : q+1 ≤ q+3)) (placements_pos _ _).le (by positivity)
  have hu : (w:ℝ)+j+1 ≤ 2*k := by exact_mod_cast hr
  have he := placements_next w j
  apply le_trans (mul_le_mul_of_nonneg_right hl (placements_pos _ _).le)
  rw [mul_right_comm,he,mul_assoc,mul_comm (placements w j)]
  exact mul_le_mul_of_nonneg_right hu (mul_pos (placements_pos _ _) (placements_pos _ _)).le

end Patterns.Weighted.AxisFlow
