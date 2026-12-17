import Mathlib.Algebra.BigOperators.Ring.Finset
import Patterns.ConvTransport

/-! The score identity with both nonzero boundary corrections. -/

noncomputable section
namespace Patterns.Conv
open Finset

/-- The product of two entries from the same input. -/
def paired (a : ℕ → ℝ) (i k : ℕ) : ℝ := a i * a k

/-- Products of two diagonal rows, with lengths l and d, tested at the sum
of their first indices. Length zero represents the empty row. -/
def bracket (P Q : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (l d : ℕ) : ℝ :=
  ∑ i ∈ range l, ∑ k ∈ range d, P i k * Q (l-1-i) (d-1-k) * f (i+k)

def kernel (s t : ℝ) (a b f : ℕ → ℝ) (n i j : ℕ) : ℝ :=
  score s a i * f (j+1) + score t b (n-i) * f j

def flux (s t : ℝ) (a b f : ℕ → ℝ) (n d : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ k ∈ range d,
    row a b n i * row a b (d-1) k * kernel s t a b f n i (i+k)

def edge (s t : ℝ) (a b f : ℕ → ℝ) (m d : ℕ) : ℝ :=
  ∑ k ∈ range d, row a b (d-1) k *
    (s * a 0 * b m * f k + t * a m * b 0 * f (m+k))

namespace Profile
variable {s t c : ℝ} {a b : ℕ → ℝ} (p : Profile s c a) (q : Profile t c b)
include p q

theorem score_sum (f : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ range (n+1), row a b n i * kernel s t a b f n i (i+k)) +
    (s * a 0 * b (n+1) * f k + t * a (n+1) * b 0 * f (n+1+k)) =
    ((n:ℝ)+s+t+1) * ∑ i ∈ range (n+2), row a b (n+1) i * f (i+k) := by
  let X (i : ℕ) := ((i:ℝ)+s) * row a b (n+1) i * f (i+k)
  let Y (i : ℕ) := ((n:ℝ)+1-i+t) * row a b (n+1) i * f (i+k)
  have h1 : (∑ i ∈ range (n+1), row a b n i * kernel s t a b f n i (i+k)) =
      ∑ i ∈ range (n+1), (X (i+1)+Y i) := by
    refine sum_congr rfl fun i hi => ?_
    have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have ha := p.pos i
    have hb := q.pos (n-i)
    simp only [X, Y, row, kernel, score, Nat.cast_add, Nat.cast_one, Nat.cast_sub h,
      show n+1-(i+1) = n-i by omega, show n+1-i = n-i+1 by omega,
      show i+1+k = i+k+1 by omega]
    field_simp
    ring
  have h2 : ((n:ℝ)+s+t+1) * (∑ i ∈ range (n+2), row a b (n+1) i * f (i+k)) =
      ∑ i ∈ range (n+2), (X i+Y i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold X Y
    ring
  have hx : X 0 = s*a 0*b (n+1)*f k := by
    simp only [X, row, Nat.cast_zero, Nat.sub_zero, zero_add]; ring
  have hy : Y (n+1) = t*a (n+1)*b 0*f (n+1+k) := by
    simp only [Y, row, Nat.cast_add, Nat.cast_one, Nat.sub_self]; ring
  rw [h1, h2, sum_add_distrib, sum_add_distrib, sum_range_succ' X, sum_range_succ Y (n+1), hx, hy]
  ring

theorem flux_eq (f : ℕ → ℝ) (n d : ℕ) :
    flux s t a b f n d + edge s t a b f (n+1) d =
      ((n:ℝ)+s+t+1) * bracket (paired a) (paired b) f (n+2) d := by
  unfold flux edge bracket
  rw [sum_comm, ← sum_add_distrib, sum_comm (s := range (n+2)), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he := congrArg (fun x => row a b (d-1) k * x) (p.score_sum q f n k)
  dsimp only at he
  rw [mul_add, mul_sum, mul_left_comm _ ((n:ℝ)+s+t+1), mul_sum] at he
  refine Eq.trans ?_ (he.trans ?_)
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    ring
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [paired, row, show n+2-1 = n+1 by omega]
    ring

theorem edge_mono (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    edge s t a b f (n+1) n ≤ edge s t a b f n (n+1) := by
  let X (m d k : ℕ) := row a b (d-1) k * (s * a 0 * b m * f k)
  let Y (m d k : ℕ) := row a b (d-1) k * (t * a m * b 0 * f (m+k))
  have e (m d : ℕ) : edge s t a b f m d =
      (∑ k ∈ range d, X m d k) + ∑ k ∈ range d, Y m d k := by
    simp only [edge, mul_add, sum_add_distrib, X, Y]
  rw [e, e, sum_range_succ (X n (n+1)), sum_range_succ' (Y n (n+1))]
  have hnn (d k : ℕ) := (p.row_pos q d k).le
  apply add_le_add
  · refine le_add_of_le_of_nonneg ?_ ?_
    · refine sum_le_sum fun k hk => ?_
      have h := mem_range.mp hk
      have he := q.cross (show n-1-k ≤ n by omega)
      rw [show n-1-k+1 = n-k by omega] at he
      have hp := mul_nonneg (mul_nonneg (p.pos k).le (mul_nonneg p.shift (p.pos 0).le)) (hf k)
      simp only [X, row, Nat.add_sub_cancel]
      linarith only [mul_le_mul_of_nonneg_left he hp]
    · exact mul_nonneg (hnn _ _) (mul_nonneg (mul_nonneg
        (mul_nonneg p.shift (p.pos 0).le) (q.pos n).le) (hf _))
  · refine le_add_of_le_of_nonneg ?_ ?_
    · refine sum_le_sum fun k hk => ?_
      have he := p.cross (mem_range.mp hk).le
      have hp := mul_nonneg (mul_nonneg (q.pos (n-1-k)).le
        (mul_nonneg q.shift (q.pos 0).le)) (hf (n+1+k))
      simp only [Y, row, Nat.add_sub_cancel, show n-(k+1) = n-1-k by omega,
        show n+(k+1) = n+1+k by omega]
      linarith only [mul_le_mul_of_nonneg_left he hp]
    · exact mul_nonneg (hnn _ _) (mul_nonneg (mul_nonneg
        (mul_nonneg q.shift (p.pos n).le) (q.pos 0).le) (hf _))

end Profile
end Patterns.Conv
