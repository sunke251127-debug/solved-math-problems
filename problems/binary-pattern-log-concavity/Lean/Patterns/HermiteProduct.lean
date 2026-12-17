import Patterns.HermitePolynomial

/-! After removing the constant term, balancing the two indices increases
every coefficient of the product. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

theorem product_nonneg (i j n : ℕ) : 0 ≤ (E i * E j).coeff n := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (coeff_nonneg _ _) (coeff_nonneg _ _)

private lemma balance_zero {i j : ℕ} (h : i ≤ j) :
    (E i * E (j+2)).coeff 0 ≤ (E (i+2) * E j).coeff 0 := by
  simp [coeff_mul,coeff_zero]
  have hh : (i:ℝ) ≤ j := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+2 by positivity)
  have ha := mul_le_mul_of_nonneg_right (add_le_add_left hh 2)
    (mul_nonneg (half_nonneg (i+2)) (half_nonneg j))
  linarith [congrArg (fun a => a*half j) (half_step i),
    congrArg (fun a => a*half i) (half_step j)]

private lemma move {i j : ℕ} (n : ℕ)
    (h : (E i * E (j+2)).coeff n ≤ (E (i+2) * E j).coeff n) :
    (E (i+1) * E (j+2)).coeff (n+1) ≤ (E (i+2) * E (j+1)).coeff (n+1) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n+1 by positivity)
  rw [← coeff_derivative,← coeff_derivative,derivative_mul,derivative_mul,
    deriv_E,deriv_E,deriv_E,deriv_E,coeff_add,coeff_add]
  linarith

private lemma first (n j : ℕ) :
    (E 0 * E (j+2)).coeff (n+1) ≤ (E 1 * E (j+1)).coeff (n+1) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n+1 by positivity)
  rw [← coeff_derivative,← coeff_derivative,derivative_mul,derivative_mul,
    deriv_zero,deriv_E,deriv_E 0,deriv_E,zero_mul,zero_add,coeff_add]
  exact le_add_of_nonneg_right (product_nonneg _ _ _)

theorem product_balance (n i j : ℕ) (h : i ≤ j) :
    (E i * E (j+2)).coeff (n+1) ≤ (E (i+1) * E (j+1)).coeff (n+1) := by
  induction n generalizing i j with
  | zero =>
    cases i with
    | zero => exact first _ _
    | succ i => exact move 0 (balance_zero (by omega))
  | succ n ih =>
    cases i with
    | zero => exact first _ _
    | succ i =>
      apply move
      refine (ih i j (by omega)).trans ?_
      by_cases ht : j=i+1
      · subst j
        rw [mul_comm (E (i+1))]
      · obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1, by omega⟩
        exact ih (i+1) k (by omega)

def plain (m : ℕ) : ℝ[X] :=
  E m * E m - E (m-3) * E (m+3)

theorem plain_coeff (n m : ℕ) (hm : 3 ≤ m) : 0 ≤ (plain m).coeff (n+1) := by
  obtain ⟨r,rfl⟩ : ∃ r, m=r+3 := ⟨m-3,by omega⟩
  rw [plain,coeff_sub,sub_nonneg,Nat.add_sub_cancel]
  exact (product_balance n r (r+4) (by omega)).trans
    ((product_balance n (r+1) (r+3) (by omega)).trans
      (product_balance n (r+2) (r+2) le_rfl))

end Patterns.Hermite
