import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Elementary exponential lower bounds

The quadratic remainder at zero starts a bootstrap. Above 9 and
above 11 we only need tangent bounds at one point each.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real

theorem e_lower : 2.71828 < exp 1 := by
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 10
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem exp_two_terms {u : ℝ} (hu : 0 ≤ u) : 1+u+u^2/2 ≤ exp u := by
  have h := sum_le_exp_of_nonneg hu 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private theorem steep {u b c : ℝ} (hb : 2 ≤ b)
    (h : (c+1)*b^2 ≤ exp b) (hu : b ≤ u) : 1 + u + c*u^2 ≤ exp u := by
  have hp : 0 < b := by linarith
  have hv : u/b ≤ exp ((u-b)/2) := by
    apply le_trans _ (add_one_le_exp _)
    rw [div_le_iff₀ hp]
    nlinarith
  have hq := pow_le_pow_left₀ (div_nonneg (by linarith) hp.le) hv 2
  have ht := mul_le_mul h hq (sq_nonneg _) (exp_pos _).le
  rw [← exp_nat_mul,← exp_add,show b + ↑(2:ℕ)*((u-b)/2) = u by push_cast; ring] at ht
  rw [show (c+1)*b^2*(u/b)^2 = (c+1)*u^2 by field_simp] at ht
  nlinarith only [ht,show 2 ≤ u by linarith]

theorem exp_nine {u : ℝ} (hu : 9 ≤ u) : 1 + u + 90*u^2 ≤ exp u := by
  apply steep (b := 9) (by norm_num) _ hu
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num)
    (show 2.7 ≤ exp 1 by linarith [e_lower]) 9
  rw [← exp_nat_mul] at h
  norm_num at h ⊢
  linarith only [h]

theorem exp_eleven {u : ℝ} (hu : 11 ≤ u) : 1 + u + 450*u^2 ≤ exp u := by
  apply steep (b := 11) (by norm_num) _ hu
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num)
    (show 2.7 ≤ exp 1 by linarith [e_lower]) 11
  rw [← exp_nat_mul] at h
  norm_num at h ⊢
  linarith only [h]

end Patterns.Density.Barrier
