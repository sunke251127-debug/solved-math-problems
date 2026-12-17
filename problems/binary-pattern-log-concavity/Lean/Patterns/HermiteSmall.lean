import Patterns.HermiteChecks

/-! The only indices that can determine the threshold are 7 and 20. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

theorem plain_except (m : ℕ) (hm : 3 ≤ m) (h : m ≠ 7) :
    0 < (plain m).eval (62/125) := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨s,hs⟩ := he
    obtain ⟨r,rfl⟩ : ∃ r, m=2*r+4 := ⟨s-2,by omega⟩
    exact origin_pos (plain_tail _ hm) (plain_even r) (by norm_num)
  obtain ⟨s,hs⟩ := ho
  rcases (show m=3 ∨ m=5 ∨ 9 ≤ m from by omega) with h₁ | h₁ | h₁
  · exact h₁.symm ▸ plain_at_3
  · exact h₁.symm ▸ plain_at_5
  · obtain ⟨r,rfl⟩ : ∃ r, m=2*r+9 := ⟨s-4,by omega⟩
    exact plain_far r

theorem adjusted_except (m : ℕ) (hm : 3 ≤ m) (h : m ≠ 20) :
    0 < (adjusted m).eval (61/160) := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨s,hs⟩ := he
    rcases (show m=4 ∨ m=6 ∨ m=8 ∨ m=10 ∨ m=12 ∨ m=14 ∨ m=16 ∨ m=18 ∨
        22 ≤ m from by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hi
    · exact adjusted_at_4
    · exact adjusted_at_6
    · exact adjusted_at_8
    · exact adjusted_at_10
    · exact adjusted_at_12
    · exact adjusted_at_14
    · exact adjusted_at_16
    · exact adjusted_at_18
    · obtain ⟨r,rfl⟩ : ∃ r, m=2*r+22 := ⟨s-11,by omega⟩
      exact adjusted_far r
  · obtain ⟨s,hs⟩ := ho
    obtain ⟨r,rfl⟩ : ∃ r, m=2*r+3 := ⟨s-1,by omega⟩
    exact origin_pos (adjusted_tail _ hm) (adjusted_odd r) (by norm_num)

theorem plain_quadratic : 0 < (plain 7).coeff 2 := by
  norm_num [plain, coeff_sub, product_coeff, Finset.sum_range_succ, coeff_E, half, Nat.factorial]

theorem adjusted_quadratic : 0 < (adjusted 20).coeff 2 := by
  rw [adjusted_eq, previous_eq 16]
  simp only [coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative]
  norm_num [plain, coeff_sub, product_coeff, Finset.sum_range_succ, coeff_E, half, Nat.factorial]

end Patterns.Hermite
