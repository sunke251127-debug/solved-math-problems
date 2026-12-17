import Patterns.TwoRunWords
import Mathlib.Data.Nat.Choose.Basic

namespace Patterns.TwoRun

private def pick (k i : ℕ) : ℕ := if i = k then 1 else 0

private theorem no_weight (n : ℕ) : wordSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem zero_pick (a b n : ℕ) :
    part a b false n (fun i => pick 0 (1+i)) = 0 := by
  change wordSum n (fun p => if [false].isPrefixOf (p ++ [true]) then
    pick 0 (1+score a b (p ++ [true])) else 0) = 0
  simp [pick, no_weight]

/-- Below the factor length, the first bit is determined by the parity
    of the number of transitions. Only the statistic counting `10` remains. -/
private theorem short_parts (a b n k : ℕ) (h : n ≤ a+b) :
    part (a+1) (b+1) true n (pick k) = n.choose (2*k) ∧
    part (a+1) (b+1) false n (pick k) = n.choose (2*k+1) := by
  induction n generalizing k with
  | zero =>
    constructor
    · change pick k (score (a+1) (b+1) [true]) = _
      rw [score_one]
      cases k <;> simp [pick, score, occurrences, Nat.mul_succ]
    · rfl
  | succ n ih =>
    have prev := fun i => ih i (by omega)
    constructor
    · rw [part_one, (prev k).1]
      cases k with
      | zero => simp [zero_pick]
      | succ k =>
        have shift : (fun i => pick (k+1) (1+i)) = pick k := by
          funext i
          simp [pick, Nat.add_comm 1 i]
        rw [shift, (prev k).2, show 2*(k+1) = (2*k+1)+1 by omega,
          Nat.choose_succ_succ']
    · have recF := part_zero a b n (pick k)
      rw [if_neg (by omega), if_neg (by omega), (prev k).1, (prev k).2] at recF
      rw [Nat.choose_succ_succ']
      omega

/-- When the long factor cannot fit in the word, only the transitions
    from one to zero contribute. This also handles the empty word. -/
theorem count_short {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : n < a+b) (k : ℕ) :
    count a b n k = n.choose (2*k+1) := by
  obtain ⟨a, rfl⟩ : ∃ i, a = i+1 := ⟨a-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ i, b = i+1 := ⟨b-1, by omega⟩
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨one, zero⟩ := short_parts a b n k (by omega)
    rw [count_split, Nat.choose_succ_succ', Nat.add_comm]
    exact congr (congrArg Nat.add one) zero

end Patterns.TwoRun
