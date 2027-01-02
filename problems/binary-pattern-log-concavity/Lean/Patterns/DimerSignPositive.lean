import Patterns.DimerSignDet
import Patterns.DimerSignProducts

/-!
# The lower coefficients have the expected sign

Only the boundary term at an even central length still needs
a separate calculation. When the length is odd we retain
a lower bound by the uncorrected middle product.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {r t : ℤ} {e : ℝ}

theorem below (hr : 1 ≤ r) (ht : t < r-1) (he : 0 ≤ e) (N : ℤ) (s : ℕ) :
    0 ≤ detAt N s r e t := by
  have ha : 0 ≤ r-1 := by omega
  rw [decompose]
  exact add_nonneg (add_nonneg (part_lower (by omega) (Or.inl rfl) (by omega) N s)
    (mul_nonneg he (add_nonneg (part_lower ha (Or.inr rfl) ht N s)
      (mixed_nonneg _ _ _ _)))) (mul_nonneg (sq_nonneg e) (part_lower ha (Or.inl rfl) ht N s))

theorem penultimate (b : ℕ) (he : 0 ≤ e) (N : ℤ) (s : ℕ) :
    part N s (2*(b:ℤ)+1) 0 (2*(b:ℤ)) ≤ detAt N s (2*(b:ℤ)+1) e (2*(b:ℤ)) := by
  rw [decompose,add_sub_cancel_right]
  apply le_add_of_le_of_nonneg
  · apply le_add_of_nonneg_right
    exact mul_nonneg he (add_nonneg (part_even b (Or.inr rfl) N s)
      (mixed_nonneg _ _ _ _))
  exact mul_nonneg (sq_nonneg e) (part_even b (Or.inl rfl) N s)

theorem odd_lower (b : ℕ) (he : 0 ≤ e) (ht : t < 2*(b:ℤ)+1) (N : ℤ) (s : ℕ) :
    0 ≤ detAt N s (2*(b:ℤ)+1) e t := by
  rcases lt_or_ge t (2*(b:ℤ)) with hv|hv
  · exact below (by omega) (by omega) he _ _
  have hh : t=2*(b:ℤ) := by omega
  subst t
  exact (part_lower (a:=2*(b:ℤ)+1) (t:=2*(b:ℤ)) (by omega) (Or.inl rfl) (by omega) N s).trans (penultimate b he N s)

theorem plain_lower (hr : 0 ≤ r) (ht : t < r) (N : ℤ) (s : ℕ) :
    0 ≤ detAt N s r 0 t := by
  rw [det_zero]
  exact part_lower hr (Or.inl rfl) ht N s

theorem top_even (b : ℕ) (e : ℝ) (N : ℤ) (s : ℕ) :
    0 ≤ detAt N s (2*(b:ℤ)) e (2*(b:ℤ)) := by
  rw [det_high (by omega : 2*(b:ℤ)-1 < 2*(b:ℤ))]
  exact part_even b (Or.inl rfl) N s

end Patterns.Weighted.DimerSign
