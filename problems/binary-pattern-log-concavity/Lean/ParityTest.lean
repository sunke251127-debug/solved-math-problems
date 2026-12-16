import Patterns.ParityRate
import Patterns.ParityExamples

/-! Direct enumeration, closed forms, the support convention, equality
in a limiting direction, rigidity and the first-order law. -/

noncomputable section
namespace Patterns.Parity
open Filter Topology

example : pairs false true 3 4 1=16 := by
  rw [pairs_eq _ _ (by decide) (by decide)]
  norm_num [twoWords,Conv.convolve,oneWord,deg,Finset.sum_range_succ,Nat.choose]

example : pairs true false 2 2 2=0 := by
  rw [pairs_eq _ _ (by decide) (by decide)]
  norm_num [twoWords,Conv.convolve,oneWord,deg,Finset.sum_range_succ,Nat.choose]

example : pairs false false 2 2 1=2 := by
  norm_num [pairs,Weighted.sumWords,hits,TwoRun.occurrences]

example : bound false false 1=4/3 := first_values.1
example : bound false true 1=5/4 := first_values.2.1
example : bound true true 1=6/5 := first_values.2.2.2.1
example : bound false false 2=33/20 := first_values.2.2.2.2
example : optimalLength false true 1=1/Real.sqrt 5 := mixed_first_ratio

example (K : ℕ) : optimalLength true true K=1 := by
  simp [optimalLength,lengthRatio,chosen,fraction]

example (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hc : 0 < pairs false false n m k) : 33/20 < gap false false n m k := by
  rw [← first_values.2.2.2.2]
  exact cutoff_strict hn hm (by decide) hk hc

example : sInf {x : ℝ | ∃ n m k, 1 ≤ n ∧ 1 ≤ m ∧ 1 ≤ k ∧
    0 < pairs true false n m k ∧ x=gap true false n m k} = 5/4 :=
  (cutoff_sInf _ _ (by decide)).trans first_values.2.2.1

example (n m k : ℕ → ℕ) (K : ℕ) (hK : 1 ≤ K)
    (hn : ∀ᶠ i in atTop, 1 ≤ n i) (hm : ∀ᶠ i in atTop, 1 ≤ m i)
    (hk : ∀ᶠ i in atTop, K ≤ k i)
    (hc : ∀ᶠ i in atTop, 0 < pairs true true (n i) (m i) (k i))
    (he : Tendsto (fun i => gap true true (n i) (m i) (k i)) atTop
      (𝓝 (bound true true K))) :
    Tendsto (fun i => |((m i:ℝ)-n i)/(m i+n i)|) atTop (𝓝 0) := by
  simpa [direction,orient,target] using ((minimizing_iff hK hn hm hk hc).mp he).2.2

example : Tendsto (fun K : ℕ => ((2:ℝ)*K+2)*(2-bound true true K)) atTop (𝓝 5) := by
  convert bound_scaled true true using 1
  · funext K
    norm_num [size]
    left
    ring
  · norm_num [firstOrder]

example : Tendsto (fun K : ℕ => ((2:ℝ)*K+1)*(2-bound false true K))
    atTop (𝓝 (3+(root^2-4)/2)) := by
  convert bound_scaled false true using 1
  · funext K
    norm_num [size]
  · norm_num [firstOrder]

end Patterns.Parity
