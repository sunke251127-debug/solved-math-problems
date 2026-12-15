import Patterns.ConvProfile
import Patterns.ConvFlow

/-! Transport from one total score to the next, tested against any function
of the first splitting index and the sum of the two splitting indices. -/

noncomputable section
namespace Patterns.Conv
open Finset

def row (a b : ℕ → ℝ) (n i : ℕ) : ℝ := a i * b (n-i)

namespace Profile
variable {s t c : ℝ} {a b : ℕ → ℝ} (p : Profile s c a) (q : Profile t c b)
variable {n i : ℕ}

include p q in
theorem row_pos (n i : ℕ) : 0 < row a b n i := mul_pos (p.pos _) (q.pos _)

include p in
theorem row_r (hi : i < n) (b : ℕ → ℝ) :
    rate a (i+1) * row a b n (i+1) = row a b (n-1) i := by
  have h := p.pos (i+1)
  rw [rate, row, row, show n-1-i = n-(i+1) by omega]
  field_simp

include q in
theorem row_t (hi : i < n) (a : ℕ → ℝ) :
    rate b (n-i) * row a b n i = row a b (n-1) i := by
  have he : rate b (n-i) = b (n-1-i) / b (n-i) := by
    rw [show n-i = n-1-i+1 by omega, rate]
  have h := q.pos (n-i)
  rw [he, row, row]
  field_simp

include p q in
theorem has_flow (n : ℕ) :
    ∃ h, Flow n (rate a) (fun i => rate b (n-i)) h := by
  rcases p.gap.eq_or_lt with h|h
  · refine ⟨_, flat_flow ?_ ?_⟩
    · exact fun i hi _ => p.rate_flat h.symm i hi
    · intro i hi
      exact (q.rate_flat h.symm (n-i) (by omega)).trans
        (q.rate_flat h.symm (n-0) (by omega)).symm
  · exact ⟨_, (p.geometry q h n).flow⟩

end Profile

private theorem transfer {x y u v w z a b d e : ℝ} (hz : 0 < z)
    (hy : y * u = z) (hx : x * v = z)
    (hh : x * y = a * y * d + x * b * (1-e)) :
    w * z = a * w * v * d + b * w * u * (1-e) := by
  apply mul_left_cancel₀ hz.ne'
  calc
    z * (w*z) = x*y*(w*u*v) := by
      calc
        _ = (y*u)*(w*(x*v)) := by rw [hy, hx]
        _ = _ := by ring
    _ = (a*y*d + x*b*(1-e))*(w*u*v) := by rw [hh]
    _ = z * (a*w*v*d+b*w*u*(1-e)) := by
      calc
        _ = (y*u)*(a*w*v*d)+(x*v)*(b*w*u*(1-e)) := by ring
        _ = _ := by rw [hy, hx]; ring

namespace Flow

variable {n : ℕ} {s t c : ℝ} {a b : ℕ → ℝ} {h : ℕ → ℕ → ℝ}
variable (w : Flow n (rate a) (fun i => rate b (n-i)) h)
variable (p : Profile s c a) (q : Profile t c b)
include w p q

theorem split_row {i k : ℕ} (hi : i ≤ n) (hk : k < n) :
    row a b n i * row a b (n-1) k =
    row a b (n-1) (i-1) * row a b n (k+1) * h i (k+1) +
    row a b (n-1) i * row a b n k * (1-h (i+1) k) := by
  rw [transfer (w := row a b n i) (p.row_pos q (n-1) k) (q.row_t hk a) (p.row_r hk b)
    (w.balance i hi k hk)]
  congr 1
  · cases i with
    | zero => simp only [w.low _ hk, mul_zero]
    | succ i => rw [p.row_r (Nat.lt_of_succ_le hi), Nat.add_sub_cancel]
  · rcases hi.eq_or_lt with e|e
    · rw [e, w.high _ hk.le, sub_self, mul_zero, mul_zero]
    · rw [q.row_t e]

theorem transport (L : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (n+1), ∑ k ∈ range n,
      row a b n i * row a b (n-1) k * L i (i+k)) =
    ∑ i ∈ range n, ∑ k ∈ range (n+1),
      row a b (n-1) i * row a b n k *
      (h (i+1) k * L (i+1) (i+k) + (1-h (i+1) k) * L i (i+k)) := by
  let X (i k : ℕ) := row a b (n-1) (i-1) * row a b n k * h i k * L i (i+k-1)
  let Y (i k : ℕ) := row a b (n-1) i * row a b n k * (1-h (i+1) k) * L i (i+k)
  have hx : (∑ i ∈ range (n+1), ∑ k ∈ range n, X i (k+1)) =
      ∑ i ∈ range n, ∑ k ∈ range (n+1), X (i+1) k := by
    rw [sum_range_succ']
    have hz : ∑ k ∈ range n, X 0 (k+1) = 0 := by
      apply sum_eq_zero
      intro k hk
      simp only [X, w.low (k+1) (mem_range.mp hk), mul_zero, zero_mul]
    rw [hz, add_zero]
    apply sum_congr rfl
    intro i hi
    rw [sum_range_succ' (fun k => X (i+1) k)]
    simp only [X, w.first (i+1) (mem_range.mp hi), mul_zero, zero_mul, add_zero]
  have hy : (∑ i ∈ range (n+1), ∑ k ∈ range n, Y i k) =
      ∑ i ∈ range n, ∑ k ∈ range (n+1), Y i k := by
    rw [sum_range_succ]
    have hz : ∑ k ∈ range n, Y n k = 0 := by
      apply sum_eq_zero
      intro k hk
      simp only [Y, w.high k (mem_range.mp hk).le, sub_self, mul_zero, zero_mul]
    rw [hz, add_zero]
    apply sum_congr rfl
    intro i hi
    rw [sum_range_succ (fun k => Y i k)]
    simp only [Y, w.last i (mem_range.mp hi).le, sub_self, mul_zero, zero_mul, add_zero]
  calc
    _ = ∑ i ∈ range (n+1), ∑ k ∈ range n, (X i (k+1)+Y i k) := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
      rw [w.split_row p q (Nat.le_of_lt_succ (mem_range.mp hi)) (mem_range.mp hk)]
      simp only [X, Y, add_mul, show i+(k+1)-1 = i+k by omega]
    _ = ∑ i ∈ range n, ∑ k ∈ range (n+1), (X (i+1) k+Y i k) := by
      simp only [sum_add_distrib, hx, hy]
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      simp only [X, Y, Nat.add_sub_cancel, show i+1+k-1 = i+k by omega]
      ring

end Flow
end Patterns.Conv
