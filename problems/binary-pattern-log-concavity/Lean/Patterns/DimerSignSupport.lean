import Patterns.DimerSignMove

/-!
# The support and symmetry of the coefficient products

Both fixed lengths and the moving lengths have the same total.
An out-of-support coefficient is zero for either product,
including the empty tiling of negative length.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {N a b i t : ℤ} {s : ℕ}

theorem convolve_swap (t : ℤ) (f g : ℤ → ℝ) :
    convolve t f g = convolve t g f := by
  unfold convolve
  have hh : ∀ i ∈ Icc (0:ℤ) t, t-i ∈ Icc 0 t := by
    intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  refine sum_bij' (fun i _ => t-i) (fun i _ => t-i) hh hh ?_ ?_ ?_
  · exact fun i _ => sub_sub_cancel _ _
  · exact fun i _ => sub_sub_cancel _ _
  intro i _
  change f i * g (t-i) = g (t-i) * f (t-(t-i))
  rw [sub_sub_cancel,mul_comm]

theorem coef_nonneg (N : ℤ) (s : ℕ) (a i : ℤ) : 0 ≤ coef N s a i :=
  mul_nonneg (W_nonneg _ _) (D_nonneg _ _)

theorem coef_out (N : ℤ) (s : ℕ) (hi : i < 0 ∨ a < 2*i) : coef N s a i = 0 := by
  rw [coef,W_out hi,zero_mul]

theorem coef_bounds (hi : coef N s a i ≠ 0) : 0 ≤ i ∧ 2*i ≤ a := by
  by_contra h
  exact hi (coef_out _ _ (by omega))

theorem convolve_out (N : ℤ) (s u : ℕ) (ht : a+b < 2*t) :
    convolve t (coef N s a) (coef N u b) = 0 := by
  apply sum_eq_zero
  intro i _
  rcases lt_or_ge a (2*i) with h|h
  · rw [coef_out _ _ (.inr h),zero_mul]
  rw [coef_out _ _ (.inr (by omega : b < 2*(t-i))),mul_zero]

theorem convolve_neg (N : ℤ) (s u : ℕ) (t b : ℤ) (ha : a < 0) :
    convolve t (coef N s a) (coef N u b) = 0 := by
  apply sum_eq_zero
  intro i _
  rw [coef_out _ _ (by omega : i < 0 ∨ a < 2*i),zero_mul]

end Patterns.Weighted.DimerSign
