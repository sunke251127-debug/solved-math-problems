import Patterns

/-! Literal two-run counts. Test all orientations, a nonintegral weight,
a whole class of unbounded lengths, a large cutoff and a sharp equality. -/

open Patterns Patterns.Weighted Patterns.Weighted.Family
noncomputable section

private def five (b s : Bool) : Family :=
  ⟨b,s,1,2,by decide,1,zero_le_one,le_rfl⟩

example (b s : Bool) :
    (five b s).best false 1 =
      (if b then (if s then 14/27 else 166/169) else (if s then 163/169 else 8/9)) := by
  rw [all_initial]
  cases b <;> cases s <;> norm_num [initialConstant,five]

example :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ 2 ≤ k ∧ 0 < TwoRun.count 2 3 n k ∧
      x = TwoRun.scaled 2 3 n k} = 20155/20164 := by
  rw [TwoRun.all_sInf 1 2 2 (by decide)]
  norm_num [TwoRun.cutoff,firstOddAtLeast,TwoRun.C]

example :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ 2 ≤ k ∧ 0 < (five true false).words n k ∧
      x = (five true false).gap false n k} = 20155/20164 := by
  rw [all_sInf _ _ _ (by decide)]
  norm_num [best,cutoff,column,scale,gamma,det,mass,correction,model,five,min_def]

private def half : Family := ⟨true,true,2,1,by decide,1/2,by norm_num,by norm_num⟩

example (x : ℝ) :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < half.words n k → x < half.gap true n k) ↔
      x ≤ 8/9 := by
  rw [all_uniform_iff _ _ _ le_rfl]
  norm_num [best,cutoff,column,scale,gamma,det,mass,correction,model,half,min_def]

example (N : ℕ) :
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), 3 ≤ w.a+w.b ∧ w.z ≤ 1/2 ∧ 1 ≤ n ∧
      N ≤ n ∧ 1 ≤ k ∧ 0 < w.words n k ∧ x = w.gap false n k} = 16/27 := by
  rw [common_sInf 3 (by decide) _ (by norm_num) (by norm_num) N]
  norm_num [common]

example (w : Family) (n k : ℕ) (hn : 1 ≤ n) (hk : 1000 ≤ k) (hi : 0 < w.words n k) :
    w.best false 1000 < w.gap false n k :=
  w.all_cutoff_bound _ _ (by decide) _ _ hn hk hi

example (w : Family) (hp : 2 ≤ w.a+w.b) (n : ℕ) (hn : 1 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → w.words n (k-1)*w.words n (k+1) ≤ w.words n k^2 :=
  (w.all_row_iff n hn).mpr (fun h => by omega)

private def tie : Family := ⟨true,true,0,1,by decide,67/72,by norm_num,by norm_num⟩

example :
    tie.words 9 1^2 = tie.words 9 0 * tie.words 9 2 := by
  have hi : 0 < tie.words 9 1 := by
    rw [(tie.weighted_three_first_counts (by decide) rfl rfl 9 (by decide)).2.1]
    norm_num [Nat.choose]
  apply (tie.all_equality_iff 9 1 (by decide) le_rfl hi).mpr
  norm_num [tie,criticalWeight]
