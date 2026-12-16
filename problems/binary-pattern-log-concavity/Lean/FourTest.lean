import Patterns

/-! Cross-check both normalizations and all boundary choices using literal counts.
The middle split has a separate test in the original integer notation. -/

open Patterns
open Patterns.Weighted
open Patterns.Weighted.Family

noncomputable section

private def half (b u : Bool) : Family :=
  ⟨b,u,1,1,by decide,1/2,by norm_num,by norm_num⟩

example : (half true false).best false 1 = 164/169 := by
  rw [weighted_four_best _ (by decide)]
  norm_num [fourConstant,half]

example : (half false true).best false 1 = 159/169 := by
  rw [weighted_four_best _ (by decide)]
  norm_num [fourConstant,half]

example : (half false false).best false 1 = 7/8 := by
  rw [weighted_four_best _ (by decide)]
  norm_num [fourConstant,half]

example : (half true true).best false 1 = 1/2 := by
  rw [weighted_four_best _ (by decide)]
  norm_num [fourConstant,half]

example (x : ℝ) :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < (half true true).words n k →
      x < (half true true).gap true n k) ↔ x ≤ 3/4 := by
  rw [weighted_four_uniform_iff _ (by decide) _ _ le_rfl]
  norm_num [best,cutoff,column,scale,gamma,mass,det,correction,model,half,min_def]

private def down : Family := ⟨true,true,2,0,by decide,1,by norm_num,le_rfl⟩

example :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ 2 ≤ k ∧ 0 < down.words n k ∧
      x = down.gap false n k} = 7/9 := by
  rw [weighted_four_sInf _ (by decide) _ _ (by decide)]
  norm_num [best,cutoff,column,scale,gamma,mass,det,correction,model,down,min_def]

example (w : Family) (hp : w.a+w.b=2) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    w.words n (k-1)*w.words n (k+1) ≤ w.words n k^2 := by
  by_contra! hh
  have h := ((through_four_reversal_iff w hp.le n k hn hk).mp hh).1
  omega

example (z : ℝ) (hz : 0 ≤ z) (ht : z ≤ 1) (b u : Bool) (K n k : ℕ)
    (hK : 1 ≤ K) (hn : 1 ≤ n) (hk : K ≤ k) :
    let w : Family := ⟨b,u,0,2,by decide,z,hz,ht⟩
    0 < w.words n k → w.best false K < w.gap false n k :=
  weighted_four_cutoff_bound _ rfl _ _ hK _ _ hn hk

example :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ 0 < TwoRun.count 2 2 n k ∧
      x = TwoRun.scaled 2 2 n k} = 47/49 := by
  rw [TwoRun.through_four_sInf 1 1 1 le_rfl le_rfl]
  norm_num [TwoRun.cutoff,firstOddAtLeast,TwoRun.C]

example :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ 2 ≤ k ∧ 0 < TwoRun.count 2 2 n k ∧
      x = TwoRun.scaled 2 2 n k} = 1675/1681 := by
  rw [TwoRun.through_four_sInf 1 1 2 le_rfl (by decide)]
  norm_num [TwoRun.cutoff,firstOddAtLeast,TwoRun.C]
