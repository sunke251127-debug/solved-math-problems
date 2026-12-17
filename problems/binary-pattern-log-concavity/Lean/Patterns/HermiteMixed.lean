import Patterns.HermiteParity

/-! A boundary dimer replaces E by E' + 2 X E. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

def B (m : ℕ) : ℝ[X] := derivative (E m) + X * (C 2 * E m)
def adjusted (m : ℕ) : ℝ[X] := B m * B m - B (m-3) * B (m+3)
def previous (m : ℕ) : ℝ[X] :=
  derivative (E m) * derivative (E m) - derivative (E (m-3)) * derivative (E (m+3))

theorem adjusted_eq (m : ℕ) :
    adjusted m = previous m + X * (C 2 * derivative (plain m) + X * (C 4 * plain m)) := by
  unfold adjusted previous B plain
  rw [map_sub,derivative_mul,derivative_mul]
  rw [show C (4:ℝ) = C 2 ^ 2 by rw [← map_pow]; norm_num]
  ring

theorem previous_three : previous 3 = E 2 * E 2 := by
  unfold previous
  rw [deriv_E 2,deriv_zero,zero_mul,sub_zero]

theorem previous_eq (n : ℕ) : previous (n+4) = plain (n+3) := by
  unfold previous plain
  rw [show n+4-3=n+1 by omega,show n+3-3=n by omega,
      show n+4+3=n+3+3+1 by omega,deriv_E,deriv_E,deriv_E]

theorem previous_coeff (n m : ℕ) (h : 3 ≤ m) :
    0 ≤ (previous m).coeff (n+1) := by
  by_cases hm : m=3
  · rw [hm,previous_three]
    exact product_nonneg _ _ _
  obtain ⟨r,rfl⟩ : ∃ r, m=r+4 := ⟨m-4,by omega⟩
  rw [previous_eq]
  exact plain_coeff n _ (by omega)

theorem adjusted_coeff (n m : ℕ) (hm : 3 ≤ m) :
    0 ≤ (adjusted m).coeff (n+1) := by
  rw [adjusted_eq,coeff_add,coeff_X_mul,coeff_add,coeff_C_mul,coeff_derivative]
  refine add_nonneg (previous_coeff _ _ hm) ?_
  cases n with
  | zero =>
    simp only [coeff_X_mul_zero,add_zero,Nat.cast_zero,zero_add,mul_one]
    exact mul_nonneg (by norm_num) (plain_coeff 0 _ hm)
  | succ n =>
    rw [coeff_X_mul,coeff_C_mul]
    cases n with
    | zero =>
      push_cast
      linarith [plain_linear m hm]
    | succ i =>
      have ha := plain_coeff i m hm
      have hb := plain_coeff (i+1+1) m hm
      positivity

theorem adjusted_odd (r : ℕ) : 0 < (adjusted (2*r+3)).coeff 0 := by
  rw [adjusted_eq,coeff_add,coeff_X_mul_zero,add_zero]
  cases r with
  | zero =>
    rw [show 2*0+3=3 by rfl,previous_three]
    norm_num [coeff_mul,coeff_zero,half]
  | succ r =>
    rw [show 2*(r+1)+3=2*r+1+4 by omega,previous_eq]
    exact plain_even r

end Patterns.Hermite
