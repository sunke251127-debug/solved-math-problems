import Patterns.ConvFibonacci

/-! A concrete separation between individual and total cutoffs.
All counts are evaluated after proving a finite natural-number recurrence. -/

namespace Patterns.Conv
open Finset

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

private theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, sum_range_succ, ih]

private def fast (n k : ℕ) : ℕ :=
  total (fun m => T (k+2) m * ((n-m).descFactorial k / k.factorial))
    (min n (k+2)+1)

private theorem fast_eq (n k : ℕ) (hn : 1 ≤ n) : fast n k = wordCount n k := by
  rw [fast, total_eq, wordCount_eq_M n k hn, M]
  simp only [← Nat.choose_eq_descFactorial_div_factorial]
  refine sum_subset (range_mono (by omega)) ?_
  intro m hm h
  have := mem_range.mp hm
  have := mt mem_range.mpr h
  simp [T, show ¬ m ≤ k+2 by omega]

private def many (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | m+1, k => total (fun i => fast n i * many n m (k-i)) (k+1)

private theorem many_eq (n m k : ℕ) (hn : 1 ≤ n) :
    many n m k = tuples 0 (List.replicate m n) k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [many, total_eq, List.replicate_succ, tuples_cons]
    exact sum_congr rfl fun i _ => by rw [fast_eq n _ hn, ih, Nat.zero_add]

theorem three_counts :
    tuples 0 [400,400,400] 3 = 8312521313 ∧
    tuples 0 [400,400,400] 4 = 3940312031115 ∧
    tuples 0 [400,400,400] 5 = 1499265675762744 := by
  rw [show [400,400,400] = List.replicate 3 400 by rfl]
  simp only [← many_eq 400 3 _ (by decide)]
  decide +kernel

/-- The single-word cutoff at four fails for a sum of three words. -/
theorem three_below_cutoff :
    0 < tuples 0 [400,400,400] 4 ∧ tupleGap 0 [400,400,400] 4 < cutoffConstant 4 := by
  have hc : cutoffConstant 4 = (436:ℝ)/441 := by
    change 1 - (5:ℕ)/(Nat.fib 8:ℝ)^2 = (436:ℝ)/441
    rw [show Nat.fib 8 = 21 by decide]
    norm_num
  obtain ⟨h₃,h₄,h₅⟩ := three_counts
  constructor
  · rw [h₄]
    decide
  · rw [hc, tupleGap, gap, tupleRow, tupleRow, tupleRow, show 4-1 = (3:ℕ) by decide,
      h₃, h₄, h₅]
    norm_num

end Patterns.Conv
