import Patterns.AxisFlowShortWalk

/-!
# A two-step binomial minor

Keep the two falling factors in the upper argument
as natural numbers. The product estimate then holds
on and off the support without a case split.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

theorem paired_fall (n j : ℕ) :
    ((j+1)*(j+2))*n.choose (j+2) = n.choose j*((n-j)*(n-(j+1))) := by
  calc
    _ = n.choose (j+1+1)*(j+1+1)*(j+1) := by ring
    _ = n.choose (j+1)*(j+1)*(n-(j+1)) := by
      rw [Nat.choose_succ_right_eq n (j+1)]
      ring
    _ = _ := by rw [Nat.choose_succ_right_eq n j]; ring

theorem paired_minor (n j : ℕ) :
    ((j+3)*(j+4))*(n.choose j*n.choose (j+4)) ≤
      ((j+1)*(j+2))*n.choose (j+2)^2 := by
  have ht : (n-(j+2))*(n-(j+2+1)) ≤ (n-j)*(n-(j+1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc
    _ = ((j+2+1)*(j+2+2))*n.choose (j+2+2)*n.choose j := by ring
    _ = n.choose (j+2)*((n-(j+2))*(n-(j+2+1)))*n.choose j := by rw [paired_fall]
    _ ≤ n.choose (j+2)*((n-j)*(n-(j+1)))*n.choose j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
    _ = n.choose (j+2)*(n.choose j*((n-j)*(n-(j+1)))) := by ring
    _ = _ := by rw [← paired_fall]; ring

theorem short_minor (n j : ℕ) :
    (((j:ℝ)+3)*(j+4))*(shifted n j 0*shifted n (j+4) 0) ≤
      (((j:ℝ)+1)*(j+2))*shifted n (j+2) 0^2 := by
  simp only [shifted,Nat.zero_le,if_true,Nat.sub_zero]
  exact_mod_cast paired_minor n j

end Patterns.Weighted.AxisFlow
