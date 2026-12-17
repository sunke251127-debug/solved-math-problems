import Patterns.ConvDifferences

/-! Exact initial differences of a pair of scaled gaps, for any
unit-weight diagonal of the binary-word matrix. -/

namespace Patterns.FastMatrix
open Finset Conv.Differences

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

private theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, sum_range_succ, ih]

def count (n r s : ℕ) : ℕ :=
  total (fun m => T r m * ((n-m).descFactorial s / s.factorial))
    (min n r+1)

theorem count_eq (n r s : ℕ) : count n r s = M n r s := by
  rw [count, total_eq, M]
  simp only [← Nat.choose_eq_descFactorial_div_factorial]
  refine sum_subset (range_mono (by omega)) ?_
  intro m hm h
  have := mem_range.mp hm
  have := mt mem_range.mpr h
  simp [T, show ¬ m ≤ r by omega]

theorem count_degree (N r s : ℕ) (h : r ≤ N) :
    Degree s (fun t => (count (t+N) r s : ℤ)) := by
  let a := fun i t : ℕ => (T r i : ℤ) * (((t+(N-i)).choose s) : ℤ)
  have he (t : ℕ) : (count (t+N) r s : ℤ) = ∑ i ∈ range (r+1), a i t := by
    rw [count, total_eq, min_eq_right (by omega)]
    simp only [← Nat.choose_eq_descFactorial_div_factorial, Nat.cast_sum, Nat.cast_mul]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp [a, show t+N-i=t+(N-i) by omega]
  simp_rw [he]
  exact Degree.sum _ a fun i _ => ((Degree.choose s).shift (N-i)).scale _

def denom (n a b k : ℕ) := (count n (k+a) (k+b):ℤ)^2

def numer (n a b k : ℕ) : ℤ :=
  ((k:ℤ)+1) * (denom n a b k -
    (count n (k-1+a) (k-1+b):ℤ) * count n (k+1+a) (k+1+b))

def cross (n a b j k : ℕ) : ℤ :=
  numer n a b k * denom n a b j - numer n a b j * denom n a b k

theorem denom_degree (N a b k : ℕ) (h : k+a ≤ N) :
    Degree (2*(k+b)) (fun t => denom (t+N) a b k) := by
  have hc := count_degree N (k+a) (k+b) h
  simpa only [denom,pow_two,two_mul] using hc.mul hc

theorem numer_degree (N a b k : ℕ) (hk : 1 ≤ k) (h : k+1+a ≤ N) :
    Degree (2*(k+b)) (fun t => numer (t+N) a b k) := by
  have hc := (count_degree N (k-1+a) (k-1+b) (by omega)).mul
    (count_degree N (k+1+a) (k+1+b) h)
  rw [show k-1+b+(k+1+b)=2*(k+b) by omega] at hc
  simpa only [numer,sub_eq_add_neg,neg_one_mul] using
    ((denom_degree N a b k (by omega)).add (hc.scale (-1))).scale ((k:ℤ)+1)

theorem cross_degree (N a b j k : ℕ) (hj : 1 ≤ j) (hk : j < k) (h : k+1+a ≤ N) :
    Degree (2*(j+k+2*b)) (fun t => cross (t+N) a b j k) := by
  have hl := (numer_degree N a b k (by omega) h).mul (denom_degree N a b j (by omega))
  have hr := (numer_degree N a b j hj (by omega)).mul (denom_degree N a b k (by omega))
  rw [show 2*(k+b)+2*(j+b)=2*(j+k+2*b) by omega] at hl
  rw [show 2*(j+b)+2*(k+b)=2*(j+k+2*b) by omega] at hr
  simpa only [cross,sub_eq_add_neg,neg_one_mul] using hl.add (hr.scale (-1))

end Patterns.FastMatrix
