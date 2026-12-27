import Patterns.SmallSignPairs

/-!
# Control the missing corner using the first two offsets

Pascal gives X₂ ≤ X₁ ≤ X₀. Two exact steps of the binomial
ratio then suffice. No division by a possibly absent term is needed.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open DimerSign

variable {p t : ℤ}

theorem step_X (s : ℕ) (t i : ℤ) :
    X s t i * ((t:ℝ)-i) = X s t (i+1) * (order s + ((t:ℝ)-i)) := by
  have he := D_ratio (s+1) (t-(i+1))
  rw [show t-(i+1)+1=t-i by omega] at he
  push_cast at he
  unfold X order
  linarith only [he]

theorem X_le (s : ℕ) (t i : ℤ) : X s t (i+1) ≤ X s t i := by
  have he := D_step s (t-(i+1))
  rw [show t-(i+1)+1=t-i by omega] at he
  unfold X
  rw [he]
  exact le_add_of_nonneg_right (D_nonneg _ _)

theorem X_corner (s : ℕ) (hp : 1 ≤ p) (t : ℤ) :
    ((t:ℝ)-p)*X s t 0 ≤ ((t:ℝ)+1)*X s t 2 + 2*order s*X s t 1 := by
  have h := X_le s t 0
  rw [zero_add] at h
  have h' := X_le s t 1
  rw [show (1:ℤ)+1=2 by decide] at h'
  have e := step_X s t 0
  have e' := step_X s t 1
  rw [zero_add,Int.cast_zero] at e
  rw [show (1:ℤ)+1=2 by decide,Int.cast_one] at e'
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  linarith only [e,e',h,mul_le_mul_of_nonneg_left h' (order_pos s).le,
    mul_le_mul_of_nonneg_right hp' (X_nonneg s t 0),X_nonneg s t 2]

theorem corner_le (s : ℕ) (hp : 1 ≤ p) (ht : p < t) :
    scale s t * (Y s t 0*Z s t p 0) ≤
      order s*((t:ℝ)+1)*(X s t p*X s t 2) +
        2*order s^2*(X s t p*X s t 1) := by
  have he := mul_le_mul_of_nonneg_left (X_corner s hp t)
    (mul_nonneg (order_pos s).le (X_nonneg s t p))
  exact (corner s hp ht).trans (by linarith only [he])

end Patterns.Weighted.SmallSign
