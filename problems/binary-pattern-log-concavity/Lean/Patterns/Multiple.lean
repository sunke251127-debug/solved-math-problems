import Patterns.TwoRunWords
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-! A failure of log-concavity obtained by adjoining two overlapping factors.
All counts below refer to literal words with last bit one. -/

namespace Patterns.Multiple

open Patterns.TwoRun

/-- Count 10, 001 and 011, including every overlapping occurrence. -/
def score (xs : List Bool) : ℕ :=
  occurrences [true, false] xs + occurrences [false, false, true] xs +
    occurrences [false, true, true] xs

def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, k => wordSum n (fun p => if score (p ++ [true]) = k then 1 else 0)

private def part (u v : Bool) (n k : ℕ) : ℕ :=
  wordSum n (fun p => if score (u :: v :: (p ++ [true])) = k then 1 else 0)

private theorem split (n k : ℕ) :
    count (n+3) k = part false false n k + part true false n k +
      (part false true n k + part true true n k) := by
  simp only [count, wordSum, List.cons_append, wordSum_add, part]

private def hit (u v w : Bool) : Bool := if u then !v else w

private theorem head_score (u v w : Bool) (xs : List Bool) :
    score (u :: v :: w :: xs) =
      (if hit u v w then 1 else 0) + score (v :: w :: xs) := by
  cases u <;> cases v <;> cases w <;>
    simp [score, hit, occurrences, List.isPrefixOf_cons₂] <;> omega

private def liftPart (u v w : Bool) (n k : ℕ) : ℕ :=
  if hit u v w then (if k = 0 then 0 else part v w n (k-1)) else part v w n k

private theorem sum_zero (n : ℕ) : wordSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [wordSum, zero_add] using ih

private theorem lift_part (u v w : Bool) (n k : ℕ) :
    wordSum n (fun p => if score (u :: v :: w :: (p ++ [true])) = k then 1 else 0)
      = liftPart u v w n k := by
  cases k <;> cases h : hit u v w <;>
    simp [head_score, h, liftPart, part, sum_zero, Nat.one_add]

private theorem step (u v : Bool) (n k : ℕ) :
    part u v (n+1) k = liftPart u v false n k + liftPart u v true n k := by
  unfold part
  rw [wordSum, wordSum_add]
  simp only [List.cons_append, lift_part]

private theorem states (n : ℕ) :
    part false false (n+4) 0 = 0 ∧ part false false (n+4) 1 = 1 ∧
    part false false (n+4) 2 = n+5 ∧
    part false true (n+4) 0 = 0 ∧ part false true (n+4) 1 = 1 ∧
    part false true (n+4) 2 = 3 ∧
    part true false (n+4) 0 = 0 ∧ part true false (n+4) 1 = 0 ∧
    part true false (n+4) 2 = 2 ∧
    part true true (n+4) 0 = 1 ∧ part true true (n+4) 1 = 1 ∧
    part true true (n+4) 2 = 2*n+7 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have next (u v : Bool) (k : ℕ) := step u v (n+4) k
    rw [show n.succ + 4 = n+4+1 by omega]
    rcases ih with ⟨a,b,c,d,e,_,g,h,i,j,l,p⟩
    simp [next, liftPart, hit, a, b, c, d, e, g, h, i, j, l, p]
    omega

/-- The linear formula is uniform from n=7. The value at n=6 is exceptional. -/
theorem first_three (n : ℕ) :
    count (n+7) 0 = 1 ∧ count (n+7) 1 = 3 ∧ count (n+7) 2 = 3*n+17 := by
  rw [show n+7 = n+4+3 by omega]
  have hs := states n
  simp only [split]
  omega

/-- The first column strictly violates ordinary log-concavity from n=5 on. -/
theorem fails_iff (n : ℕ) :
    count n 1 ^ 2 < count n 0 * count n 2 ↔ 5 ≤ n := by
  by_cases hn : 7 ≤ n
  · obtain ⟨t, rfl⟩ : ∃ t, n=t+7 := ⟨n-7, by omega⟩
    obtain ⟨a, b, c⟩ := first_three t
    rw [a, b, c, one_mul]
    omega
  · have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Even a negative uniform bound fails in this fixed column. -/
theorem unbounded_below (c : ℝ) :
    ∃ n : ℕ, 5 ≤ n ∧ 0 < count n 1 ∧
      2 * (1 - (count n 0 : ℝ) * count n 2 / (count n 1 : ℝ)^2) < c := by
  obtain ⟨t, ht⟩ := exists_nat_gt (-3*c/2)
  obtain ⟨a, b, d⟩ := first_three t
  refine ⟨t+7, by omega, by omega, ?_⟩
  rw [a, b, d]
  push_cast
  linarith

end Patterns.Multiple
