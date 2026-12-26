import Patterns.JointLaw
import Patterns.JointWords

/-!
# Degrees of the literal row polynomials

Every extra occurrence contains its own transition. At fixed score k
there are at most k/2 extra marks, except when the base counts descents
and the extra counts ascents. The fixed final bit is essential.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Polynomial Axis
open TwoRun (occurrences)

private theorem drop_start (u : Bool) (v : List Bool) (hv : v ≠ []) (x : Bool) (w : List Bool) :
    occurrences (u :: v) (x :: w) ≤ occurrences v w := by
  induction w generalizing x with
  | nil => cases v with
    | nil => contradiction
    | cons a v => cases u <;> cases x <;> exact le_rfl
  | cons y w ih =>
    rw [occ_cons,occ_cons v]
    refine Nat.add_le_add ?_ (ih y)
    simp only [List.isPrefixOf_cons₂]
    split
    · next h => rw [if_pos (Bool.and_eq_true_iff.mp h).2]
    · exact Nat.zero_le _

private theorem drop_end (v s w : List Bool) :
    occurrences (v ++ s) w ≤ occurrences v w := by
  induction w with
  | nil => exact le_rfl
  | cons x w ih =>
    rw [occ_cons,occ_cons v]
    refine Nat.add_le_add ?_ ih
    split
    · next h =>
      rw [if_pos (List.isPrefixOf_iff_prefix.mpr
        ((List.prefix_append v s).trans (List.isPrefixOf_iff_prefix.mp h)))]
    · exact Nat.zero_le _

theorem hits_le_turns (u : Bool) (a b : ℕ) (w : List Bool) :
    occurrences (block u (a+1) (b+1)) w ≤ occurrences [u,!u] w := by
  induction a with
  | zero =>
    rw [block,List.replicate_succ, List.replicate_zero,List.replicate_succ]
    exact drop_end [u,!u] (List.replicate b (!u)) w
  | succ a ih =>
    rw [block,List.replicate_succ,List.cons_append]
    apply le_trans _ ih
    cases w with
    | nil => exact le_rfl
    | cons x w =>
      have hv : block u (a+1) (b+1) ≠ [] := by simp [block]
      refine (drop_start u _ hv x w).trans ?_
      rw [occ_cons _ x]
      exact Nat.le_add_left _ _

theorem turns (w : List Bool) :
    occurrences [false,true] (w++[true]) = occurrences [true,false] (w++[true]) +
      (if w.head? = some false then 1 else 0) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.cons_append,occ_cons [false,true] x,occ_cons [true,false] x,ih]
    cases w with
    | nil => cases x <;> decide
    | cons y w =>
      cases x <;> cases y <;> simp [List.isPrefixOf_cons₂] <;> omega

theorem hits_le (c : Center) (w : List Bool) :
    occurrences (block c.start (c.a+1) (c.b+1)) (w++[true]) ≤
      occurrences [c.base,!c.base] (w++[true]) + rowShift c := by
  apply (hits_le_turns _ _ _ _).trans
  unfold rowShift
  cases c.base <;> cases c.start <;> simp [turns]
  split <;> omega

private theorem sum_degree (n b : ℕ) (f : List Bool → ℚ[X])
    (h : ∀ w, (f w).natDegree ≤ b) :
    (polySum n f).natDegree ≤ b := by
  induction n generalizing f with
  | zero => exact h []
  | succ n ih =>
    rw [polySum]
    apply ih
    exact fun w => natDegree_add_le_of_degree_le (h _) (h _)

theorem row_degree (c : Center) (k : ℕ) :
    (rowPolynomial c k).natDegree ≤ (k + rowShift c)/2 := by
  apply sum_degree
  intro w
  dsimp only
  split
  · next h =>
    rw [natDegree_X_pow]
    have ht := hits_le c w
    omega
  · simp

theorem center_degree (c : Center) :
    (centerLaw c).num.natDegree ≤ c.k + rowShift c ∧
      (centerLaw c).den.natDegree ≤ c.k + rowShift c := by
  have h₁ := row_degree c (c.k-1)
  have h₂ := row_degree c c.k
  have h₃ := row_degree c (c.k+1)
  have hd : (rowPolynomial c c.k^2).natDegree ≤ c.k + rowShift c := by
    rw [natDegree_pow]
    omega
  have ht : (rowPolynomial c (c.k-1)*rowPolynomial c (c.k+1)).natDegree ≤ c.k + rowShift c :=
    natDegree_mul_le.trans (by have := c.hk; omega)
  have hm : ((c.k:ℚ[X])+1).natDegree ≤ 0 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  exact ⟨natDegree_mul_le.trans ((Nat.add_le_add hm
    ((natDegree_sub_le _ _).trans (max_le hd ht))).trans (by simp)),hd⟩

end Patterns.Weighted.Joint
