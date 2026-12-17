import Patterns.TwoRunStep
import Patterns.TwoRunWords

namespace Patterns.TwoRun

private def atScore (k i : Nat) : Nat := if i = k then 1 else 0

private theorem empty_weight (n : Nat) : wordSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem part_dead (a b n : Nat) (bit : Bool) :
    part a b bit n (fun _ => 0) = 0 := by
  change wordSum n (fun p => if [bit].isPrefixOf (p ++ [true]) then 0 else 0) = 0
  simp [empty_weight]

private theorem part_shift (a b n k : Nat) (bit : Bool) :
    part a b bit n (fun i => atScore k (1+i)) =
    if k = 0 then 0 else part a b bit n (atScore (k-1)) := by
  cases k with
  | zero =>
    have h : (fun i => atScore 0 (1+i)) = (fun _ => 0) := by
      funext i
      simp [atScore]
    rw [h, part_dead]
    rfl
  | succ k =>
    have h : (fun i => atScore (k+1) (1+i)) = atScore k := by
      funext i
      simp [atScore, Nat.add_comm 1 i]
    rw [h]
    rfl

/-- The two rows separately enumerate words beginning with one and zero.
    In both rows the final one is fixed and the prefix has length `n`. -/
private theorem parts_eq_rows (a b n k : Nat) :
    part (a+1) (b+1) true n (atScore k) = row (a+b) k n k ∧
    part (a+1) (b+1) false n (atScore k) = row (a+b) (k+1) n k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      rw [row_true_zero, row_false_zero]
      constructor
      · change atScore k (score (a+1) (b+1) [true]) = _
        rw [score_one]
        simp [score, occurrences, atScore, eq_comm]
      · rfl
    | succ n =>
      have prev := ih n (by omega)
      constructor
      · rw [part_one, part_shift, row_true_succ, (prev k).1]
        cases k with
        | zero => rfl
        | succ k => simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, (prev k).2]
      · have short := ih (n-(a+b)) (by omega)
        have h := part_zero a b n (atScore k)
        rw [(prev k).1, (prev k).2, (short k).1, part_shift, (short (k-1)).1] at h
        exact Nat.add_right_cancel (h.trans (row_false_succ (a+b) n k).symm)

/-- The sum of the two binomial rows counts the original overlapping
    occurrences in all length-`n+1` words ending in one. -/
theorem count_eq_rows (a b n k : Nat) :
    count (a+1) (b+1) (n+1) k = row (a+b) k n k + row (a+b) (k+1) n k := by
  obtain ⟨one, zero⟩ := parts_eq_rows a b n k
  rw [count_split, Nat.add_comm]
  exact congr (congrArg Nat.add one) zero

end Patterns.TwoRun
