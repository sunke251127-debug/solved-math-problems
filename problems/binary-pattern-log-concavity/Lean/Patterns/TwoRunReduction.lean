import Patterns.TwoRunBounds
import Patterns.TwoRunShort
import Patterns.TwoRunSparse

namespace Patterns.TwoRun

/-- When n is too short for the second factor, the first factor alone
gives a binomial subsequence with room to spare in the column bound. -/
theorem short_column_bound (a b n k : ℕ) (hs : n < a+b+2) (hk : 1 ≤ k)
    (hi : 0 < count (a+1) (b+1) n k) :
    column (a+b) k < scaled (a+1) (b+1) n k := by
  have eq := count_short (a := a+1) (b := b+1) (n := n) (by omega) (by omega) (by omega)
  rw [eq] at hi
  have hn : 2*k+1 ≤ n := by
    by_contra! h
    rw [Nat.choose_eq_zero_of_lt h] at hi
    omega
  simp only [scaled, eq]
  exact (column_le_five_fourths _ _).trans_lt (sparse_gap n k hk hn)

private theorem gap_algebra (a b c u v w t d : ℝ)
    (hb : 0 < b) (hv : 0 < v) (hd : v^2-u*w=d) :
    1 + d*t/v^2 < (t+1)*(1-a*c/b^2) ↔ v^2*(t+1)*(a*c) < t*u*w*b^2 := by
  rw [← hd]
  field_simp
  constructor <;> intro h <;> linarith only [h]

/-- Exact integer criterion for the strict comparison with the column limit.
It avoids signed arithmetic by using the determinant identity for C. -/
theorem gap_gt_iff (p n k : ℕ) (hk : 1 ≤ k) (hi : 0 < coeff p n k) :
    column p k < gap p n k ↔
      C p k ^ 2 * (k+1) * (coeff p n (k-1) * coeff p n (k+1)) <
        k * C p (k-1) * C p (k+1) * coeff p n k ^ 2 := by
  have hc := C_cassini p (k-1)
  rw [show k-1+1 = k by omega, show k-1+2 = k+1 by omega] at hc
  unfold column gap
  rw [gap_algebra _ _ _ _ _ _ _ _ (by exact_mod_cast hi)
    (by exact_mod_cast C_pos p k) hc]
  norm_cast

/-- Reduction of the general finite claim to an integer inequality. All
remaining indices are interior and the longer pattern fits in the word. -/
theorem remaining_iff :
    (∀ a b n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < count (a+1) (b+1) n k →
      column (a+b) k < scaled (a+1) (b+1) n k) ↔
    (∀ p n k : ℕ, 2 ≤ p → p+2 ≤ n → 1 ≤ k → 2*k+3 ≤ n →
      C p k ^ 2 * (k+1) * (coeff p n (k-1) * coeff p n (k+1)) <
        k * C p (k-1) * C p (k+1) * coeff p n k ^ 2) := by
  constructor
  · intro h p n k hp hn hk hi
    have hpos := (coeff_pos_iff p n k hp).mpr (by omega)
    have hh := h p 0 n k (by omega) hk (by rw [count_eq_coeff]; exact hpos)
    rw [scaled_eq_gap] at hh
    exact (gap_gt_iff p n k hk hpos).mp hh
  · intro h a b n k hn hk hi
    by_cases hs : a+b ≤ 1
    · exact small_column_bound a b n k hs hn hk hi
    by_cases ht : n < a+b+2
    · exact short_column_bound a b n k ht hk hi
    have hp : 2 ≤ a+b := by omega
    by_cases he : 2*k+3 ≤ n
    · rw [scaled_eq_gap]
      rw [count_eq_coeff] at hi
      exact (gap_gt_iff _ _ _ hk hi).mpr (h _ n k hp (by omega) hk he)
    · apply last_column_bound _ _ _ _ hk
      exact Nat.eq_zero_of_not_pos (fun hh => he (by
        have := (count_pos_iff a b n (k+1) hp).mp hh
        omega))

end Patterns.TwoRun
