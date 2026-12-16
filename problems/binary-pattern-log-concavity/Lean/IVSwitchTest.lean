import Patterns

/-! Check the full-row comparison at both sides of a late transition,
a truncated one-entry row, a different split and a non-unit tail. -/

open Patterns.Weighted
open Patterns.Weighted.Down

noncomputable section

private def left : Family := ⟨true,true,0,1,by decide,1,by norm_num,le_rfl⟩
private def right : Family := ⟨true,true,1,0,by decide,1,by norm_num,le_rfl⟩
private def long : Family := ⟨true,true,1,1,by decide,1,by norm_num,le_rfl⟩

private theorem cutoff8 : SwitchAt 1 8 2308 := by simp [SwitchAt]

example : Winner left 2307 8 8 := by
  have hh := (three_support left rfl rfl rfl rfl 2307 8 (by decide)).mpr (by decide)
  exact unit_winner left rfl rfl rfl rfl cutoff8 2307 (by decide) hh

example : Winner right 2308 8 9 := by
  have hh := (three_support right rfl rfl rfl rfl 2308 8 (by decide)).mpr (by decide)
  exact unit_winner right rfl rfl rfl rfl cutoff8 2308 (by decide) hh

example : Winner left 4 2 2 := by
  have hh := (three_support left rfl rfl rfl rfl 4 2 (by decide)).mpr (by decide)
  exact unit_winner left rfl rfl rfl rfl (show SwitchAt 1 2 9 by simp [SwitchAt])
    4 (by decide) hh

example (k : ℕ) (hk : 7 < k) (n : ℕ) (hn : 1 ≤ n) (h : 0 < left.words n k) :
    left.gap false n 7 < left.gap false n k :=
  unit_odd left rfl rfl rfl rfl n 7 k hn (by decide) (by decide) hk h

example (n : ℕ) (hn : 1 ≤ n) (h : 0 < long.words n 2) (h' : 0 < long.words n 3) :
    long.gap false n 3 < long.gap false n 2 ↔ 68 ≤ n :=
  (unit_switch long rfl rfl rfl (show SwitchAt 2 2 68 by simp [SwitchAt]) n hn h h').2

private def weighted : Family :=
  ⟨true,true,0,1,by decide,49/50,by norm_num,by norm_num⟩

example (n k : ℕ) (hn : 1 ≤ n) (hk : 24 ≤ k) (h : 0 < weighted.words n k) :
    25/26 * (1 + 21/((n:ℝ)-36)) ≤ weighted.gap false n k := by
  have ht := even_tail weighted rfl rfl rfl n 24 k hn (by decide) (by decide) hk h
  convert ht using 1
  norm_num
  rw [show (n:ℝ)-24-12=n-36 by ring]
