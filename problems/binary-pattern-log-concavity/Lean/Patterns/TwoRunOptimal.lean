import Patterns.TwoRunBridge
import Patterns.TwoRunDecomp
import Patterns.TwoRunLimit
import Mathlib.Topology.Order.OrderClosed

open Filter Topology

namespace Patterns.TwoRun

/-- Use positive exponents a+1 and b+1 so that p is exactly a+b. -/
theorem count_eq_coeff (a b n k : ℕ) :
    count (a+1) (b+1) n k = coeff (a+b) n k := by
  cases n with
  | zero =>
    simp [count, coeff]
  | succ n => exact (count_eq_rows a b n k).trans (coeff_eq_rows (a+b) n k).symm

/-- Positive support for every factor of length at least four. -/
theorem count_pos_iff (a b n k : ℕ) (hp : 2 ≤ a+b) :
    0 < count (a+1) (b+1) n k ↔ 2*k+1 ≤ n := by
  rw [count_eq_coeff, coeff_pos_iff _ _ _ hp]

/-- Scaled gap computed directly by counting the two literal factors. -/
noncomputable def scaled (a b n k : ℕ) : ℝ :=
  ((k : ℝ)+1) * (1 - (count a b n (k-1) : ℝ) * (count a b n (k+1) : ℝ) /
    (count a b n k : ℝ)^2)

theorem scaled_eq_gap (a b n k : ℕ) :
    scaled (a+1) (b+1) n k = gap (a+b) n k := by
  simp only [scaled, gap, count_eq_coeff]

theorem count_leading (a b k : ℕ) :
    Tendsto (fun n : ℕ => (count (a+1) (b+1) n k : ℝ) / (n : ℝ)^k)
      atTop (𝓝 ((C (a+b) k : ℝ) / (k.factorial : ℝ))) := by
  simp only [count_eq_coeff]
  exact coeff_leading _ _

theorem scaled_tendsto (a b k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => scaled (a+1) (b+1) n k) atTop (𝓝 (column (a+b) k)) := by
  simp only [scaled_eq_gap]
  exact gap_tendsto _ _ hk

theorem scaled_cutoff_tendsto (a b r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ => scaled (a+1) (b+1) n (firstOddAtLeast r))
      atTop (𝓝 (cutoff (a+b) r)) := by
  rw [← column_firstOdd]
  exact scaled_tendsto a b _ (firstOddAtLeast_pos r hr)

/-- For every length and every cutoff, arbitrarily long supported words
witness the failure of every proposed larger uniform constant. -/
theorem larger_fails (a b r : ℕ) (hr : 1 ≤ r) (c : ℝ) (hc : cutoff (a+b) r < c)
    (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ 0 < count (a+1) (b+1) n (firstOddAtLeast r) ∧
      scaled (a+1) (b+1) n (firstOddAtLeast r) < c := by
  let j := firstOddAtLeast r
  have hnear := (scaled_cutoff_tendsto a b r hr).eventually_lt_const hc
  have hlim : 0 < (C (a+b) j : ℝ) / (j.factorial : ℝ) :=
    div_pos (by exact_mod_cast C_pos (a+b) j) (by exact_mod_cast Nat.factorial_pos j)
  have hpos := (count_leading a b j).eventually_const_lt hlim
  obtain ⟨n, hn, hp, hl⟩ := ((eventually_ge_atTop (max N 1)).and (hpos.and hnear)).exists
  refine ⟨n, by omega, by omega, ?_, hl⟩
  apply Nat.pos_of_ne_zero
  intro hz
  change count (a+1) (b+1) n j = 0 at hz
  simp [hz] at hp

/-- Upper bound on any uniform lower bound, even if equality is allowed. -/
theorem uniform_le_cutoff (a b r : ℕ) (hr : 1 ≤ r) (c : ℝ)
    (h : ∀ n k : ℕ, 1 ≤ n → r ≤ k → 0 < count (a+1) (b+1) n k →
      c ≤ scaled (a+1) (b+1) n k) : c ≤ cutoff (a+b) r := by
  by_contra! hc
  obtain ⟨n, _, hn, hp, hl⟩ := larger_fails a b r hr c hc 1
  exact (h n _ hn (le_firstOddAtLeast r) hp).not_gt hl

end Patterns.TwoRun
