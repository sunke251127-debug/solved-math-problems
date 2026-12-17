import Patterns.LongSupport
import Patterns.TiltGap

/-! Executable integer evaluation for all unit-weight two-run families.
The shape and count theorems used here are independent of saddle estimates. -/

namespace Patterns.Weighted.LongRow
open Finset FiniteRow

private def bin (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

private theorem bin_eq (n k : ℕ) : bin n k = n.choose k := by
  unfold bin
  split
  next h => exact (Nat.choose_eq_factorial_div_factorial h).symm
  next h => exact (Nat.choose_eq_zero_of_lt (by omega)).symm

private def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f n

private theorem total_eq (f : ℕ → ℤ) (n : ℕ) :
    total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,sum_range_succ,ih]

private def eval (n p g s r : ℕ) : ℤ :=
  total (fun d => total (fun j =>
    (-1:ℤ)^(d-j) * bin d j * bin (r-j) d *
      (if p*d ≤ n then (bin (n-p*d) (s+r-2*j) : ℤ) else 0)) (d+1)) (g+1)

private theorem eval_eq (n p g s r : ℕ) :
    (eval n p g s r : ℝ) = table 1 n p g 0 s r := by
  simp only [eval, total_eq, Int.cast_sum,table,layer]
  refine sum_congr rfl (fun d hd => sum_congr rfl (fun j hj => ?_))
  by_cases hu : p*d ≤ n <;> simp [term, shifted, bin_eq, hu]

private def combined (n p g o a b k : ℕ) : ℤ :=
  eval (n-o) p g (k+b) (k+a) +
    if k+a = 0 then 0 else (o:ℤ)*eval (n-o) p g (k+b) (k+a-1)

/-- n, p, upper bound on n/p, offset, row shift, degree shift, score. -/
def value (n p g o a b k : ℕ) : ℕ :=
  (combined n p g o a b k).toNat

theorem unit_count (w : Family) (n p g o a b k : ℕ) (hn : 1 ≤ n)
    (hp : w.a+w.b=p) (hp' : 2 ≤ p) (hg : n < p*(g+1))
    (ho : w.offset=o) (ha : w.model.rowShift=a)
    (hb : w.model.degreeShift=b) (hz : w.z=1) :
    (value n p g o a b k : ℝ) = w.words n k := by
  have he : w.model.boundary = (o:ℝ) := by
    rw [← ho]
    simp [Family.model,Family.offset,apply_ite]
  have h : (combined n p g o a b k : ℝ) = w.words n k := by
    rw [words_table w n k g hn (by rw [hp]; exact hg)]
    simp only [combined, hz, hp, ho, ha, hb, he, Int.cast_add, eval_eq]
    split <;> simp [eval_eq]
  have hc : (0:ℝ) ≤ (combined n p g o a b k : ℝ) :=
    h.symm ▸ (words_support w (by omega) n k hn).1
  have hi : 0 ≤ combined n p g o a b k := by exact_mod_cast hc
  rw [value,← h,← Int.cast_natCast,Int.toNat_of_nonneg hi]

end Patterns.Weighted.LongRow
