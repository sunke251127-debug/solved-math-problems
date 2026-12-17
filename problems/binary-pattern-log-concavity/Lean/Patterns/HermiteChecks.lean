import Patterns.HermiteFar

noncomputable section
namespace Patterns.Hermite
open Polynomial

private theorem evalE (a : ℝ) (n : ℕ) :
    (E n).eval a = ∑ i ∈ Finset.range (n+1), half (n-i) / (i.factorial : ℝ) * a^i := by
  simp [E,eval_finset_sum,eval_monomial]

private theorem adj_eval (a : ℝ) (r : ℕ) :
    (adjusted (r+4)).eval a =
      ((E (r+3)).eval a + 2*a*(E (r+4)).eval a)^2 -
      ((E r).eval a + 2*a*(E (r+1)).eval a) *
      ((E (r+6)).eval a + 2*a*(E (r+7)).eval a) := by
  rw [adjusted,show r+4-3=r+1 by omega,show r+4+3=r+7 by omega]
  unfold B
  rw [deriv_E,deriv_E,deriv_E]
  simp only [eval_sub,eval_add,eval_mul,eval_X,eval_C]
  ring

set_option maxHeartbeats 2000000

theorem plain_at_3 : 0 < (plain 3).eval (62/125) := by
  norm_num [plain,evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem plain_at_5 : 0 < (plain 5).eval (62/125) := by
  norm_num [plain,evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem plain_at_7 : (plain 7).eval (62/125) < 0 := by
  norm_num [plain,evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem plain_upper : 0 < (plain 7).eval (1/2) := by
  norm_num [plain,evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem adjusted_at_4 : 0 < (adjusted 4).eval (61/160) := by
  rw [adj_eval _ 0]
  norm_num [evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem adjusted_at_6 : 0 < (adjusted 6).eval (61/160) := by
  rw [adj_eval _ 2]
  norm_num [evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem adjusted_at_8 : 0 < (adjusted 8).eval (61/160) := by
  rw [adj_eval _ 4]
  norm_num [evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem adjusted_at_10 : 0 < (adjusted 10).eval (61/160) := by
  rw [adj_eval _ 6]
  norm_num [evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem adjusted_at_12 : 0 < (adjusted 12).eval (61/160) := by
  rw [adj_eval _ 8]
  norm_num [evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem adjusted_at_14 : 0 < (adjusted 14).eval (61/160) := by
  rw [adj_eval _ 10]
  norm_num [evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem adjusted_at_16 : 0 < (adjusted 16).eval (61/160) := by
  rw [adj_eval _ 12]
  norm_num [evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem adjusted_at_18 : 0 < (adjusted 18).eval (61/160) := by
  rw [adj_eval _ 14]
  norm_num [evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem adjusted_at_20 : (adjusted 20).eval (61/160) < 0 := by
  rw [adj_eval _ 16]
  norm_num [evalE,Finset.sum_range_succ,half,Nat.factorial]

theorem adjusted_upper : 0 < (adjusted 20).eval (1/2) := by
  rw [adj_eval _ 16]
  norm_num [evalE,Finset.sum_range_succ,half,Nat.factorial]

end Patterns.Hermite
