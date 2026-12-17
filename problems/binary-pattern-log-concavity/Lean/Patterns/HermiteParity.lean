import Patterns.HermiteLow

/-! The signs at the origin and the exceptional quadratic coefficient. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

theorem plain_even (r : ℕ) :
    0 < (plain (2*r+4)).coeff 0 := by
  rw [plain,show 2*r+4-3=2*r+1 by omega,show 2*r+4=2*(r+2) by omega]
  simp [coeff_sub, coeff_mul, coeff_zero, half_odd,half_even]
  positivity

theorem plain_linear (m : ℕ) (hm : 3 ≤ m) :
    0 ≤ (plain m).coeff 0 + (plain m).coeff 2 := by
  by_cases h : m=3
  · subst m
    norm_num [plain,product_coeff,Finset.sum_range_succ,coeff_sub,coeff_E,half,Nat.factorial]
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨r,hr⟩ : ∃ r, m=2*r+4 := by
      obtain ⟨s,hs⟩ := he
      exact ⟨s-2,by omega⟩
    rw [hr]
    exact add_nonneg (plain_even r).le (plain_coeff 1 _ (by omega))
  · obtain ⟨r,hr⟩ : ∃ r, m=2*r+5 := by
      obtain ⟨s,hs⟩ := ho
      exact ⟨s-2,by omega⟩
    have heq : (plain (2*r+5)).coeff 0 + (plain (2*r+5)).coeff 2 =
        (3*(r:ℝ)+10)*(r+3)*(r+4)/2 * unitMass (r+4)^2 := by
      rw [plain,show 2*r+5-3=2*r+2 by omega,show 2*r+5+3=2*r+8 by omega]
      simp only [coeff_sub,product_coeff,Finset.sum_range_succ,Finset.sum_range_zero]
      simp (disch := decide) only [low_coeff (q:=4)]
      norm_num [falling,Nat.factorial]
      ring
    rw [hr,heq]
    positivity

end Patterns.Hermite
