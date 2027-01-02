import Patterns.AxisFlowShortCore

/-!
# Recovering the constant term

It is enough to retain the configurations with no dimers.
For the optional step, use the same union bound as
for the longer walk before applying Pascal's rule.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

theorem plain_lower (hb : b ≤ 1) (hr : 1 ≤ r) (p s n : ℕ) :
    shifted n (s+r) 0 - (r:ℝ)*shifted n (s+r) p ≤ term p b s n r 0 b := by
  obtain _|r := r
  · omega
  rw [term,start,start]
  interval_cases b
  · rw [Nat.cast_zero,zero_mul,add_zero]
    simpa only [Nat.zero_add] using capped_walk_lower p s n (r+1) 0
  have h₀ := capped_walk_lower p s n (r+1) 1
  have h₁ := capped_walk_lower p s n r 1
  rw [Nat.cast_one,one_mul,← edge_pascal n 0 _ (show 1 ≤ s+(r+1) by omega),
    ← edge_pascal n p _ (show 1 ≤ s+(r+1) by omega),show s+(r+1)-1=s+r by omega]
  rw [Nat.cast_succ] at h₀ ⊢
  linarith only [h₀,h₁,LongPattern.shift_nonnegative n (s+r) (1+p)]

theorem plain_series (hz : 0 ≤ z) (p b s n r a m : ℕ) :
    term p b s n r 0 a ≤ series p b s n r a m z := by
  have ht := single_le_sum (f:=fun i => z^i * term p b s n r i a)
    (fun i (_ : i ∈ range (m+1)) => mul_nonneg (pow_nonneg hz _) (term_nn _ _ _ _ _ _ _))
    (mem_range.mpr (show 0 < m+1 by omega))
  simpa only [pow_zero,one_mul,series] using ht

end Patterns.Weighted.AxisFlow
