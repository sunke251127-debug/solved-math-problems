import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Two concave rates on opposite ends of a finite interval.
The reciprocal secants and the mixing parameters for the convolution bound. -/

noncomputable section
namespace Patterns.Conv

/-- Positive increments from the left and decrements from the right. -/
structure Geometry (n : ℕ) (r t : ℕ → ℝ) : Prop where
  left : r 0 = 0
  right : t n = 0
  up : ∀ {i k}, i < k → k ≤ n → r i < r k
  down : ∀ {i k}, i < k → k ≤ n → t k < t i
  concR : ∀ {i k}, i ≤ k → k < n → r (k+1) - r k ≤ r (i+1) - r i
  concT : ∀ {i k}, i ≤ k → k < n → t i - t (i+1) ≤ t k - t (k+1)

def det (r t : ℕ → ℝ) (i k : ℕ) : ℝ := r k * t i - r i * t k

def stop (r t : ℕ → ℝ) (i k : ℕ) : ℝ := (t i - t k) / det r t i k

def go (r t : ℕ → ℝ) (i k : ℕ) : ℝ := (r i * t k) / (r k * t i)

namespace Geometry

variable {n i j k : ℕ} {r t : ℕ → ℝ} (g : Geometry n r t)
include g

theorem rpos (hi : 0 < i) (hin : i ≤ n) : 0 < r i := by
  simpa only [g.left] using g.up hi hin

theorem tpos (hi : i < n) : 0 < t i := by
  simpa only [g.right] using g.down hi le_rfl

theorem rnn (hi : i ≤ n) : 0 ≤ r i := by
  rcases (Nat.zero_le i).eq_or_lt with h|h
  · rw [← h, g.left]
  · exact (g.rpos h hi).le

theorem tnn (hi : i ≤ n) : 0 ≤ t i := by
  rcases hi.eq_or_lt with h|h
  · rw [h, g.right]
  · exact (g.tpos h).le

theorem det_pos (hik : i < k) (hk : k ≤ n) : 0 < det r t i k := by
  apply sub_pos.mpr
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (g.down hik hk).le (g.rnn (by omega)))
    (mul_lt_mul_of_pos_right (g.up hik hk) (g.tpos (by omega)))

theorem stop_pos (hik : i < k) (hk : k ≤ n) : 0 < stop r t i k :=
  div_pos (sub_pos.mpr (g.down hik hk)) (g.det_pos hik hk)

theorem stop_right (hi : i < n) : stop r t i n = 1 / r n := by
  have hp := g.tpos hi
  simp only [stop, det, g.right, mul_zero, sub_zero]
  field_simp

theorem go_mem (hik : i < k) (hk : k ≤ n) :
    0 ≤ go r t i k ∧ go r t i k < 1 := by
  have hpos := mul_pos (g.rpos (show 0 < k by omega) hk) (g.tpos (show i < n by omega))
  exact ⟨div_nonneg (mul_nonneg (g.rnn (by omega)) (g.tnn hk)) hpos.le,
    (div_lt_one hpos).mpr (sub_pos.mp (g.det_pos hik hk))⟩

theorem go_left (k : ℕ) : go r t 0 k = 0 := by simp [go, g.left]

theorem go_right (i : ℕ) : go r t i n = 0 := by simp [go, g.right]

theorem go_fst (hij : i < j) (hjk : j < k) (hk : k ≤ n) :
    go r t i k ≤ go r t j k := by
  have hp := g.rpos (show 0 < k by omega) hk
  have h := mul_le_mul (g.up hij (by omega)).le (g.down hij (by omega)).le
    (g.tnn (show j ≤ n by omega)) (g.rnn (show j ≤ n by omega))
  apply (div_le_div_iff₀ (mul_pos hp (g.tpos (by omega))) (mul_pos hp (g.tpos (by omega)))).mpr
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hp.le (g.tnn hk))]

theorem go_snd (hij : i < j) (hjk : j < k) (hk : k ≤ n) :
    go r t i k ≤ go r t i j := by
  have hp := g.tpos (show i < n by omega)
  have h := mul_le_mul (g.down hjk hk).le (g.up hjk hk).le
    (g.rnn (show j ≤ n by omega)) (g.tnn (show j ≤ n by omega))
  apply (div_le_div_iff₀ (mul_pos (g.rpos (by omega) hk) hp)
    (mul_pos (g.rpos (by omega) (by omega)) hp)).mpr
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hp.le (g.rnn (show i ≤ n by omega)))]

private theorem step (hij : i ≤ j) (hj : j < n) :
    (r (j+1)-r j)*(t i-t (i+1)) ≤ (r (i+1)-r i)*(t j-t (j+1)) :=
  mul_le_mul (g.concR hij hj) (g.concT hij hj)
    (sub_nonneg.mpr (g.down (Nat.lt_succ_self i) (by omega)).le)
    (sub_nonneg.mpr (g.up (Nat.lt_succ_self i) (by omega)).le)

private theorem step_sum (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    (r k-r j)*(t i-t (i+1)) ≤ (r (i+1)-r i)*(t j-t k) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    linarith only [ih (by omega), g.step (show i ≤ k by omega) (by omega)]

theorem secant (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    (r k-r j)*(t i-t j) ≤ (r j-r i)*(t j-t k) := by
  induction hij using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    linarith only [ih, g.step_sum (show i ≤ j by omega) hjk hk]

theorem stop_fst (hij : i < j) (hjk : j < k) (hk : k ≤ n) :
    stop r t i k ≤ stop r t j k := by
  apply (div_le_div_iff₀ (g.det_pos (hij.trans hjk) hk) (g.det_pos hjk hk)).mpr
  unfold det
  linarith only [mul_le_mul_of_nonneg_left (g.secant hij.le hjk.le hk) (g.tnn hk)]

theorem stop_snd (hij : i < j) (hjk : j < k) (hk : k ≤ n) :
    stop r t i j ≤ stop r t i k := by
  apply (div_le_div_iff₀ (g.det_pos hij (hjk.le.trans hk)) (g.det_pos (hij.trans hjk) hk)).mpr
  unfold det
  linarith only [mul_le_mul_of_nonneg_left (g.secant hij.le hjk.le hk) (g.tnn (show i ≤ n by omega))]

end Geometry

end Patterns.Conv
