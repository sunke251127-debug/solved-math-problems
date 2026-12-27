import Patterns.AxisPressureRenewal

/-!
# Finite sums with a positive score parameter

We keep the score fugacity t separate from the extra-hit
weight in the model. No convergence or support hypotheses
are needed for the sum identities.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

open Finset

variable {Z : ℝ} (m : Model Z) {p n k : ℕ} {x t : ℝ}

def total (p : ℕ) (t : ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), mainRow m p n k * t^k

def extra (p : ℕ) (t : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, freeRow m p n k * t^k

theorem total_pad (p : ℕ) (t : ℝ) {N : ℕ} (h : n ≤ N) :
    (∑ k ∈ range (N+1), mainRow m p n k * t^k) = total m p t n := by
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro i _ hi
  rw [main_out m p (by rw [mem_range] at hi; omega : n < i),zero_mul]

theorem extra_pad (p : ℕ) (t : ℝ) {N : ℕ} (h : n ≤ N) :
    (∑ k ∈ range N, freeRow m p n k * t^k) = extra m p t n := by
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  rw [free_out m p (by rw [mem_range] at hi; omega : n ≤ i),zero_mul]

theorem earlier_sum (p n : ℕ) (t : ℝ) :
    (∑ k ∈ range (n+1), earlier m p (n-p) k * t^k) = t * extra m p t (n-p) := by
  rw [sum_range_succ',earlier,zero_mul,add_zero,mul_comm t,
    ← extra_pad m p t (Nat.sub_le n p),sum_mul]
  exact sum_congr rfl fun k _ => by rw [earlier,pow_succ,mul_assoc]

theorem extra_next (p n : ℕ) (t : ℝ) :
    extra m p t (n+1) = extra m p t n + total m p t n := by
  rw [extra,← extra_pad m p t (Nat.le_succ n),total,← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [free_succ,add_mul]

theorem total_pos (p n : ℕ) (ht : 0 < t) : 0 < total m p t n := by
  apply sum_pos' (fun i _ => mul_nonneg (main_nn m p n i) (pow_nonneg ht.le i))
  exact ⟨0,mem_range.mpr (by omega),by rw [zero_score,pow_zero,one_mul]; exact one_pos⟩

theorem extra_pos (p : ℕ) (hn : 1 ≤ n) (ht : 0 < t) : 0 < extra m p t n := by
  apply sum_pos' (fun i _ => mul_nonneg (free_nn m p n i) (pow_nonneg ht.le i))
  exact ⟨0,mem_range.mpr hn,by rw [free_zero,pow_zero,mul_one]; exact Nat.cast_pos.mpr hn⟩

end Patterns.Weighted.AxisPressure
