import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Cost of threshold comparisons and single-index marks. The combinatorial
reduction from an arm to a threshold index is in the manuscript. This module
checks the extremal arithmetic, including arbitrary interleavings of both
kinds of test in any batch.
-/
namespace Screening.Rounds

-- A mixed round uses a comparisons and s marks, leaving at most a+1
-- cells, each with residual capacity n, and at most s covered indices.
inductive Mixed : ℕ → ℕ → ℕ → Prop where
  | empty (b : ℕ) : Mixed 0 b 0
  | more {k b n m} (a s : ℕ) : Mixed k b n → m ≤ s + (a+1)*n →
      Mixed (k+1) (b+a+s) m

-- All marks in the final batch. One factor (a+1) for each earlier round.
inductive Product : ℕ → ℕ → ℕ → Prop where
  | last (b : ℕ) : Product 1 b b
  | step {k b n} (a : ℕ) : Product k b n → Product (k+1) (b+a) ((a+1)*n)

variable {k b n : ℕ}
theorem addMarks (p : Product k b n) (s : ℕ) :
    ∃ m, Product k (b+s) m ∧ n+s ≤ m := by
  induction p with
  | last b => exact ⟨_,.last _,le_rfl⟩
  | @step k b n a p ih =>
      obtain ⟨m,pm,hm⟩ := ih
      refine ⟨(a+1)*m,?_,?_⟩
      · rw [show b+a+s=b+s+a by omega]
        exact .step a pm
      · nlinarith [Nat.mul_le_mul_left (a+1) hm]

theorem normalize (h : Mixed (k+1) b n) :
    ∃ m, Product (k+1) b m ∧ n ≤ m := by
  induction k generalizing b n with
  | zero =>
    cases h with
    | more a s h le =>
      cases h
      rw [Nat.mul_zero] at le
      exact ⟨_,.last _,by omega⟩
  | succ k ih =>
    cases h with
    | @more _ b x y a s h le =>
      obtain ⟨m,pm,hm⟩ := ih h
      obtain ⟨u,pu,hu⟩ := addMarks pm s
      refine ⟨(a+1)*u,?_,?_⟩
      · rw [show b+a+s=b+s+a by omega]
        exact .step a pu
      · nlinarith [Nat.mul_le_mul_left (a+1) (show x+s≤u by omega)]

theorem reverse (p : Product k b n) : Mixed k b n := by
  induction p with
  | last b =>
    simpa using Mixed.more (m:=b) 0 b (.empty 0) (by simp)
  | step a _ ih =>
    simpa using Mixed.more a 0 ih (m:=(a+1)*_) (by simp)

theorem factor (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; omega

theorem exponential (p : Product k b n) : 2*n ≤ 2^b := by
  induction p with
  | last b =>
    cases b with
    | zero => simp
    | succ b => rw [pow_succ]; have := factor b; omega
  | @step k b n a h ih =>
    rw [pow_add]
    have := Nat.mul_le_mul ih (factor a)
    nlinarith

theorem binary (b : ℕ) : Product (b+1) (b+1) (2^b) := by
  induction b with
  | zero => exact .last 1
  | succ b ih => rw [pow_succ,Nat.mul_comm]; exact .step 1 ih

theorem mixed_bound (h : Mixed (k+1) b n) : 2*n ≤ 2^b := by
  obtain ⟨m,pm,hm⟩ := normalize h
  have := exponential pm
  omega
end Screening.Rounds
