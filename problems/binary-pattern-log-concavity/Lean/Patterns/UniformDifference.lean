import Patterns.UniformRows

/-!
# Relative first differences of a shift sum

The cost i contributes i times the forward difference. These terms
telescope to the sum minus p times its last shifted value. This increases
the degree in the estimate by one, independently of the width p.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Finset

variable {f : ℕ → ℝ} {u d : ℝ}

theorem base_change (n s a : ℕ) :
    ((n:ℝ)-a)*(shifted n s a - shifted n s (a+1)) ≤ s * shifted n s a := by
  rcases lt_or_ge a n with h|h
  · have hh := LongPattern.choose_relative (n-a) s 1
    have ha : a+1 ≤ n := h
    rw [shifted,shifted,if_pos h.le,if_pos ha,← Nat.sub_sub]
    rw [Nat.cast_sub h.le,Nat.cast_one] at hh
    linarith only [hh]
  have he : shifted n s (a+1) = 0 := by rw [shifted,if_neg (by omega)]
  rw [he,sub_zero]
  exact mul_le_mul_of_nonneg_right
    ((sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _))
    (LongPattern.shift_nonnegative _ _ _)

theorem block_change (h : ∀ a : ℕ, (u-a)*(f a - f (a+1)) ≤ d*f a) (p a : ℕ) :
    (u-a)*(block p f a - block p f (a+1)) + p * f (a+p+1) ≤
      (d+1) * block p f a := by
  unfold block
  induction p with
  | zero => simp
  | succ p ih =>
    have hi := h (a+p+1)
    push_cast at hi
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ,
      show a+1+p+1 = a+p+1+1 by omega,show a+p.succ+1 = a+p+1+1 by omega]
    linarith only [ih,hi]

theorem block_loss (h : ∀ a : ℕ, (u-a)*(f a - f (a+1)) ≤ d*f a)
    (hf : ∀ a, 0 ≤ f a) (ha : Antitone f) {v : ℝ} (hu : v ≤ u) (p a : ℕ) :
    (v-a)*(block p f a - block p f (a+1)) ≤ (d+1) * block p f a := by
  have ht : block p f (a+1) ≤ block p f a := by
    unfold block
    exact sum_le_sum fun i _ => ha (by omega)
  exact (mul_le_mul_of_nonneg_right (by linarith only [hu] : v-(a:ℝ) ≤ u-(a:ℝ)) (sub_nonneg.mpr ht)).trans
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg p) (hf (a+p+1)))).trans
      (block_change h p a))

end Patterns.Weighted.Uniform
