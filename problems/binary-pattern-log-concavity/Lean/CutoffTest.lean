import Patterns

open Patterns Filter
open scoped Topology

-- Check whole pairs of adjacent cutoffs, including the next one beyond 436/441.
example : cutoffConstant 1 = 8/9 := by
  norm_num [cutoffConstant, firstOddAtLeast, oddColumnConstant, Nat.fib_add_two]

example : cutoffConstant 2 = 61/64 ∧ cutoffConstant 3 = 61/64 := by
  norm_num [cutoffConstant, firstOddAtLeast, oddColumnConstant, Nat.fib_add_two]

example : cutoffConstant 4 = 436/441 ∧ cutoffConstant 5 = 436/441 := by
  norm_num [cutoffConstant, firstOddAtLeast, oddColumnConstant, Nat.fib_add_two]

example : cutoffConstant 6 = 3018/3025 ∧ cutoffConstant 7 = 3018/3025 := by
  norm_num [cutoffConstant, firstOddAtLeast, oddColumnConstant, Nat.fib_add_two]

-- Evaluate the scaled gap independently from the literal word count.
example : scaledGap 7 3 = 225/64 := by
  have h₂ : wordCount 7 2 = 31 := by decide
  have h₃ : wordCount 7 3 = 16 := by decide
  have h₄ : wordCount 7 4 = 1 := by decide
  norm_num [scaledGap, h₂, h₃, h₄]

section

variable (r : ℕ) (hr : 1 ≤ r)
local notation "j" => firstOddAtLeast r
local notation "C" => 1 - (j : ℝ) / (Nat.fib (j+3) : ℝ)^2

example (n k : ℕ) (hn : 1 ≤ n) (hk : r ≤ k) (hi : k ≤ (2*n-2)/3) :
    C < scaledGap n k :=
  wordCount_cutoff_bound r hr n k hn hk hi

example (c : ℝ) : (∀ n k : ℕ, 1 ≤ n → r ≤ k → k ≤ (2*n-2)/3 → c < scaledGap n k)
    ↔ c ≤ C :=
  wordCount_cutoff_uniform_constant_iff r hr c

example : sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ r ≤ k ∧ k ≤ (2*n-2)/3 ∧ x = scaledGap n k}
    = C :=
  wordCount_cutoff_sInf r hr

example : Tendsto (fun n : ℕ => scaledGap n j) atTop (𝓝 C) :=
  wordCount_cutoff_tendsto r

end
