import Patterns.Basic
import Patterns.WordRuns

namespace Patterns

private theorem runChoose_eq_choose (n k : ℕ) : runChoose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k with
                 | zero => rfl
                 | succ k => simpa only [runChoose, Nat.choose_succ_succ'] using
                     congrArg₂ Nat.add (ih k) (ih (k+1))

private theorem runBin_nat (n k : ℕ) : runBin n k = n.choose k := runChoose_eq_choose n k

private theorem runSum_eq_finSum (n : ℕ) (f : ℕ → ℕ) :
    runSum n f = ∑ q ∈ Finset.range n, f q := by
  induction n with
  | zero => simp [runSum]
  | succ n ih => simp [runSum, Finset.sum_range_succ, ih]

private theorem bin_eq_T (q k : ℕ) :
    runBin ((q : ℤ)+1) ((k : ℤ)+1-q) = T (k+2) (q+1) := by
  by_cases h : q ≤ k+1
  · have h' : q+1 ≤ k+2 := by omega
    have he : (k:ℤ)+1-q = ((k+1-q : ℕ) : ℤ) := by omega
    rw [he]
    change runBin ((q+1 : ℕ) : ℤ) _ = _
    rw [runBin_nat]
    simp [T, h', show k+2-(q+1)=k+1-q by omega]
  · rw [runBin_low_neg _ (by omega)]
    simp [T, show ¬ q+1 ≤ k+2 by omega]

/-- Literal words of length n ending in one have the binomial-sum distribution M. -/
theorem wordCount_eq_M (n k : ℕ) (hn : 1 ≤ n) : wordCount n k = M n (k+2) k := by
  obtain ⟨n,rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
  rw [wordCount_eq_runSum, runSum_eq_finSum]
  unfold M
  conv_rhs => rw [Finset.sum_range_succ']
  have ht : T (k+2) 0 = 0 := by simp [T]
  rw [ht, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro q hq
  rw [bin_eq_T]
  have hqn : q ≤ n := by simpa [Finset.mem_range] using hq
  rw [show (n : ℤ)-q = ((n-q : ℕ) : ℤ) by omega, runBin_nat]
  rw [show n+1-(q+1)=n-q by omega]

end Patterns
