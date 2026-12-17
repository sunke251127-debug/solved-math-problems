import Patterns.ConvDifferences

/-! Degree bounds for sums of two independent words with the base 01
and either downward extra of length three at unit weight. -/

namespace Patterns.Conv.TwoDown
open Finset Differences

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

private theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, sum_range_succ, ih]

private def single (n k : ℕ) : ℕ :=
  total (fun m => T (k+1) m * ((n-m).descFactorial k / k.factorial))
    (min n (k+1)+1)

private theorem single_eq (n k : ℕ) : single n k = M n (k+1) k := by
  rw [single, total_eq, M]
  simp only [← Nat.choose_eq_descFactorial_div_factorial]
  refine sum_subset (range_mono (by omega)) ?_
  intro m hm h
  have := mem_range.mp hm
  have := mt mem_range.mpr h
  simp [T, show ¬ m ≤ k+1 by omega]

def pair (n k : ℕ) : ℕ := total (fun i => single n i * single n (k-i)) (k+1)

theorem pair_eq (n k : ℕ) :
    pair n k = ∑ i ∈ range (k+1), M n (i+1) i * M n (k-i+1) (k-i) := by
  simp only [pair, total_eq, single_eq]

/-- The sign of the gap minus one, before division by the middle square. -/
def delta (n k : ℕ) : ℤ :=
  (k:ℤ) * (pair n k : ℤ)^2 - ((k:ℤ)+1) * pair n (k-1) * pair n (k+1)

private theorem single_degree (N k : ℕ) (h : k+1 ≤ N) :
    Degree k (fun t => (single (t+N) k : ℤ)) := by
  let a := fun i t : ℕ => (T (k+1) i : ℤ) * (((t+(N-i)).choose k) : ℤ)
  have he (t : ℕ) : (single (t+N) k : ℤ) = ∑ i ∈ range (k+2), a i t := by
    rw [single, total_eq, min_eq_right (by omega)]
    simp only [← Nat.choose_eq_descFactorial_div_factorial, Nat.cast_sum, Nat.cast_mul]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp [a, show t+N-i=t+(N-i) by omega]
  simp_rw [he]
  exact Degree.sum _ a fun i _ => ((Degree.choose k).shift (N-i)).scale _

theorem pair_degree (N k : ℕ) (h : k+1 ≤ N) :
    Degree k (fun t => (pair (t+N) k : ℤ)) := by
  simp only [pair, total_eq, Nat.cast_sum, Nat.cast_mul]
  apply Degree.sum (k+1) (fun i t => (single (t+N) i : ℤ) * single (t+N) (k-i))
  intro i hi
  have hi' : i ≤ k := by omega
  have e := (single_degree N i (by omega)).mul (single_degree N (k-i) (by omega))
  rwa [Nat.add_sub_of_le hi'] at e

theorem delta_degree (k : ℕ) (hk : 1 ≤ k) :
    Degree (2*k) (fun t => delta (t+(k+2)) k) := by
  have h := pair_degree (k+2) k (by omega)
  have he := h.mul h
  have hf := (pair_degree (k+2) (k-1) (by omega)).mul (pair_degree (k+2) (k+1) (by omega))
  rw [show k+k=2*k by omega] at he
  rw [show k-1+(k+1)=2*k by omega] at hf
  simpa only [delta, pow_two, sub_eq_add_neg, neg_mul, mul_assoc] using
    (he.scale k).add (hf.scale (-((k:ℤ)+1)))

end Patterns.Conv.TwoDown
