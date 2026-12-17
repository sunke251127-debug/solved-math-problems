import Patterns

/-! Literal counts, both scales, both opposite directions, and failures
for unbounded cutoffs. The activity upper bound is explicit above one. -/

open Patterns Patterns.Weighted Patterns.Weighted.Family Patterns.Nested Filter Topology
noncomputable section

private def first : Family 2 := ⟨true,false,0,1,by decide,2,by norm_num,le_rfl⟩
private def second : Family 2 := ⟨false,true,0,1,by decide,2,by norm_num,le_rfl⟩

example : first.words 7 2 = 53 ∧ second.words 7 2 = 36 := by
  rw [words_eq_entry _ 7 _ (by decide), words_eq_entry _ 7 _ (by decide)]
  norm_num [entry, row, first, second, Family.offset, model, Finset.sum_range_succ, shifted, Nat.choose]

example (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < first.words n k) :
    ((k:ℝ)+1)*(first.words n (k-1)*first.words n (k+1)) < k*first.words n k^2 :=
  first.balanced_strict (by norm_num [balanced,first]) rfl n k hn hk hu

example (N K : ℕ) (hk : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧ 0 < second.words n k ∧
      x = second.gap false n k} = 1 :=
  second.balanced_sInf (by norm_num [balanced,second]) rfl false N K hk

private def five : Family 4 := ⟨true,false,1,2,by decide,4,by norm_num,le_rfl⟩
private def unequal : Family 4 := ⟨false,true,1,2,by decide,7/2,by norm_num,by norm_num⟩

example : Tendsto (fun n => five.gap true n 101) atTop (𝓝 1) :=
  five.balanced_limit (by norm_num [balanced,five]) _ (by decide)

example (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n in atTop, ∃ j, (j = k ∨ j = k+1) ∧ 0 < unequal.words n j ∧
      unequal.gap true n j < 1 :=
  unequal.adjacent_failure (by norm_num [unequal]) (by norm_num [balanced,unequal]) k hk

example {z : ℝ} (hz : 0 ≤ z) :
    staircase.StrictFactorial true false 1 z 5 ↔ z=0 ∨ z=2 := by
  simp [staircase.pair_nonnegative_iff true false rfl hz 5 (by decide)]

example : ¬ staircase.StrictFactorial false false 1 2 101 := by
  simp [staircase.pair_iff false false rfl (by norm_num : (0:ℝ)<2) 101 (by decide)]

example (p : Chain) (a b : Bool) (n k : ℕ) :
    p.count a b 48 0 n k = p.count a b 1 0 n k := p.zero_count a b 47 n k

example (p : Chain) : p.StrictFactorial true true 8 0 1 :=
  p.zero_strict true true 7 1 le_rfl

example : sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ 4 ≤ k ∧
    0 < staircase.count true true 5 0 n k ∧
    x = staircase.gap true true 5 0 false n k} = 5/6 := by
  rw [staircase.zero_sInf true true 4 false 4 (by decide)]
  norm_num [Chain.cutoff, Chain.shift]
