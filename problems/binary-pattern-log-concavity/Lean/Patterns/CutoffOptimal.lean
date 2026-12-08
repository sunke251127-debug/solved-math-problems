import Patterns.CutoffConstant
import Patterns.CutoffFinite
import Patterns.CutoffLimit
import Mathlib.Topology.Order.OrderClosed

open Filter
open scoped Topology

namespace Patterns

/-- Every finite supported odd column lies strictly above its own limit. -/
theorem scaledGap_odd_gt (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : k ≤ (2*n-2)/3) (ho : k%2 = 1) : oddColumnConstant k < scaledGap n k := by
  have hu : 0 < wordCount n k := by
    rw [wordCount_eq_M n k hn]
    exact (diagonal_pos_iff n k).2 (by omega)
  have hU : 0 < (wordCount n k : ℝ) := by exact_mod_cast hu
  have hF' : 0 < Nat.fib (k+3) := Nat.fib_pos.mpr (by omega)
  have hF : 0 < (Nat.fib (k+3) : ℝ) := by exact_mod_cast hF'
  have hbound : (Nat.fib (k+3) : ℝ)^2 * ((k : ℝ)+1) *
      ((wordCount n (k-1) : ℝ)*(wordCount n (k+1) : ℝ)) <
      ((Nat.fib (k+3) : ℝ)^2*k+k)*(wordCount n k : ℝ)^2 := by
    exact_mod_cast wordCount_odd_fibonacci_bound n k hn hk hi ho
  unfold oddColumnConstant scaledGap
  field_simp [ne_of_gt hF, ne_of_gt hU]
  nlinarith only [hbound]

/-- The finite-length inequality, uniformly over every column retained by the cutoff. -/
theorem wordCount_cutoff_bound (r : ℕ) (hr : 1 ≤ r) (n k : ℕ) (hn : 1 ≤ n)
    (hrk : r ≤ k) (hi : k ≤ (2*n-2)/3) : cutoffConstant r < scaledGap n k := by
  have hk : 1 ≤ k := hr.trans hrk
  by_cases he : k%2 = 0
  · exact (oddColumnConstant_lt_one _ (firstOddAtLeast_pos r hr)).trans
      (scaledGap_even_gt_one n k hn hk hi he)
  · have ho : k%2 = 1 := by omega
    have hmin := odd_sequence_minimum_on_cutoff oddColumnConstant
      (fun i hi _ => (oddColumnConstant_step i hi).le) r hr k hrk ho
    exact hmin.trans_lt (scaledGap_odd_gt n k hn hk hi ho)

/-- The first retained odd column approaches the sharp constant. -/
theorem wordCount_cutoff_tendsto (r : ℕ) :
    Tendsto (fun n => scaledGap n (firstOddAtLeast r)) atTop (𝓝 (cutoffConstant r)) :=
  wordCount_odd_gap_tendsto _ (firstOddAtLeast_odd r)

/-- Every larger proposed bound fails at some supported length in the first retained odd column. -/
theorem wordCount_cutoff_larger_constant_fails (r : ℕ) (c : ℝ) (hc : cutoffConstant r < c) :
    ∃ n : ℕ, 1 ≤ n ∧ firstOddAtLeast r ≤ (2*n-2)/3 ∧ scaledGap n (firstOddAtLeast r) < c := by
  have hnear := (wordCount_cutoff_tendsto r).eventually_lt_const hc
  obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop (3*firstOddAtLeast r+2)).and hnear).exists
  exact ⟨n, by omega, by omega, hlt⟩

/-- Sharp uniform constants for the word model, in the same convention as the two earlier bounds. -/
theorem wordCount_cutoff_uniform_constant_iff (r : ℕ) (hr : 1 ≤ r) (c : ℝ) :
    (∀ n k : ℕ, 1 ≤ n → r ≤ k → k ≤ (2*n-2)/3 → c < scaledGap n k) ↔ c ≤ cutoffConstant r := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨n, hn, hi, hlt⟩ := wordCount_cutoff_larger_constant_fails r c hc
    exact (h n _ hn (le_firstOddAtLeast r) hi).asymm hlt
  · intro hc n k hn hk hi
    exact hc.trans_lt (wordCount_cutoff_bound r hr n k hn hk hi)

/-- The infimum over all finite supported gaps at and beyond a positive cutoff. -/
theorem wordCount_cutoff_sInf (r : ℕ) (hr : 1 ≤ r) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ r ≤ k ∧ k ≤ (2*n-2)/3 ∧ x = scaledGap n k}
      = cutoffConstant r := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨_, 3*r+2, r, by omega, le_rfl, by omega, rfl⟩
  · rintro x ⟨n, k, hn, hk, hi, rfl⟩
    exact (wordCount_cutoff_bound r hr n k hn hk hi).le
  · intro c hc
    obtain ⟨n, hn, hi, hlt⟩ := wordCount_cutoff_larger_constant_fails r c hc
    exact ⟨_, ⟨n, firstOddAtLeast r, hn, le_firstOddAtLeast r, hi, rfl⟩, hlt⟩

end Patterns
