import Patterns

/-! Independent checks of literal weights, sharp constants, boundary
shifts, and the failure of closure under adding arbitrary patterns. -/

open Patterns
open Patterns.Weighted

noncomputable section

private def three (v u : Bool) : Family :=
  ⟨v, u, 0, 1, by decide, 1, by norm_num, by norm_num⟩

-- The four choices use 10 or 01, plus 011 or 100.
example : (three true false).best false 1 = 8/9 := by
  norm_num [Family.best, cutoff, column, scale, gamma, mass, det,
    Family.correction, Family.model, three, min_def]

example : (three false true).best false 1 = 7/9 := by
  norm_num [Family.best, cutoff, column, scale, gamma, mass, det,
    Family.correction, Family.model, three, min_def]

example : (three false false).best false 1 = 0 := by
  norm_num [Family.best, cutoff, column, scale, gamma, mass, det,
    Family.correction, Family.model, three, min_def]

example : (three true true).best false 1 = -2/3 := by
  norm_num [Family.best, cutoff, column, scale, gamma, mass, det,
    Family.correction, Family.model, three, min_def]

example : (three true true).best true 1 = -1 := by
  norm_num [Family.best, cutoff, column, scale, gamma, mass, det,
    Family.correction, Family.model, three, min_def]

example :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ 2 ≤ k ∧ 0 < (three true false).words n k ∧
      x = (three true false).gap false n k} = 61/64 := by
  rw [Family.three_sInf _ (by decide) rfl _ 2 (by decide)]
  norm_num [Family.best, cutoff, column, scale, gamma, mass, det,
    Family.correction, Family.model, three, min_def]

example (z : ℝ) : count true false 1 2 z 3 1 = 1+z := by
  norm_num [count, sumWords, mark, block, TwoRun.occurrences, List.replicate_succ, List.isPrefixOf]

example : Multiple.count 5 2 = 11 := by decide
example : Multiple.count 6 2 = 15 := by decide
example : Multiple.count 7 2 = 17 := by decide

example : 2 * wordCount 25 0 * wordCount 25 2 = wordCount 25 1 ^ 2 :=
  ((wordCount_first_transition 25 (by decide)).2.1).mpr rfl
