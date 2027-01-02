import Patterns.LastShiftForm
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Degree in inverse word length

All rows share one variable 1/n. The two neighbor degrees add to
twice the middle degree, so the level test is of degree at most
2(k+d), with d = 1 in orientation IV and 0 otherwise.
-/

noncomputable section
namespace Patterns.Weighted.LastShift
open Axis Joint LongPattern Polynomial

theorem falling_degree (a s : ℕ) : (falling a s).natDegree ≤ s := by
  induction s with
  | zero => simp [falling]
  | succ s ih =>
    have h : ((a:Form)+s).natDegree ≤ 0 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    rw [falling]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    exact (natDegree_sub_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans ((Nat.add_le_add h le_rfl).trans (by simp))))

theorem table_degree (p b s r a : ℕ) : (table p b s r a).natDegree ≤ s := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => rw [table]; exact falling_degree _ _
    | 1 =>
      rw [table]
      refine natDegree_add_le_of_degree_le
        (natDegree_sum_le_of_forall_le _ _ fun i _ => falling_degree _ _) ?_
      exact natDegree_mul_le.trans (by rw [natDegree_natCast,zero_add]; exact falling_degree _ _)
    | j+2 =>
      rw [table]
      refine natDegree_add_le_of_degree_le
        (natDegree_sum_le_of_forall_le _ _ fun i _ => ih (j+1) (by omega) _) ?_
      exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact ih j (by omega) _)

theorem normalized_degree (c : Center) (k : ℕ) :
    (normalized c k).natDegree ≤ k+degreeShift c := by
  rw [normalized]
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact table_degree _ _ _ _ _)

theorem quotient_degree (c : Center) :
    (quotient c).top.natDegree ≤ 2*(c.k+degreeShift c) ∧
    (quotient c).bot.natDegree ≤ 2*(c.k+degreeShift c) := by
  have h₀ : ((c.k:Form)+1).natDegree ≤ 0 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  have h₁ : (normalized c c.k^2).natDegree ≤ 2*(c.k+degreeShift c) := by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ (normalized_degree _ _)
  have h₂ : (normalized c (c.k-1)*normalized c (c.k+1)).natDegree ≤
      2*(c.k+degreeShift c) :=
    natDegree_mul_le.trans ((Nat.add_le_add (normalized_degree _ _) (normalized_degree _ _)).trans
      (by have := c.hk; omega))
  exact ⟨natDegree_mul_le.trans ((Nat.add_le_add h₀
    ((natDegree_sub_le _ _).trans (max_le h₁ h₂))).trans (by simp)),h₁⟩

theorem level_degree (c : Center) (z y : ℝ) :
    (level c z y).natDegree ≤ 2*(c.k+degreeShift c) := by
  have h := quotient_degree c
  rw [level]
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans h.1)
    (natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact natDegree_map_le.trans h.2)))

end Patterns.Weighted.LastShift
