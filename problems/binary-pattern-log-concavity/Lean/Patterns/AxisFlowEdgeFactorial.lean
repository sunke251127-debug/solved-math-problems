import Patterns.AxisFlowEdgeFourUpper

/-!
# Two independent factorial rates

Bound the possible placements and the free
increments separately by Poisson coefficients.
The product has degree at most the excess.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {P K J p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R A B C : ℝ} {f g : Coeffs}

theorem poisson_choose_lower (h : u+i ≤ a+1) :
    poissonTerm u i ≤ (a.choose i:ℝ) := by
  have hh : u^i ≤ i.factorial*a.choose i := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial a i)
  rw [poissonTerm,div_le_iff₀ (by positivity),mul_comm (a.choose i:ℝ)]
  exact_mod_cast hh

theorem poisson_choose_upper (h : a ≤ v) (i : ℕ) :
    (a.choose i:ℝ) ≤ poissonTerm v i := by
  have hh : i.factorial*a.choose i ≤ v^i := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left h _)
  rw [poissonTerm,le_div_iff₀ (by positivity),mul_comm (a.choose i:ℝ)]
  exact_mod_cast hh

theorem poisson_mul (x y : ℝ) (i : ℕ) :
    poissonTerm (x*y) i = x^i*poissonTerm y i := by
  rw [poissonTerm,poissonTerm,mul_pow,mul_div_assoc]

theorem quad_series (hb : b ≤ 1) (hn : n=s+r+j) (hz : 0 ≤ z)
    (hu : u+j+1 ≤ r) (hv : 2*u+j+1 ≤ s+r)
    (ha : r ≤ v) (hc : n ≤ 2*v) :
    edgeMixed (z*u) (↑(2*u:ℕ)) j ≤ series 4 b s n r b (r/2) z ∧
    series 4 b s n r b (r/2) z ≤ edgeMixed (z*v) (↑(2*v:ℕ)) j := by
  rw [quad_truncate hb hn (by omega),mixed_eq,mixed_eq]
  constructor
  · apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [poisson_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (quad_term_lower hb (by omega : 2*i < r) (by omega : n=s+r+2*i+(j-2*i)))
    exact mul_le_mul (poisson_choose_lower (by omega)) (poisson_choose_lower (by omega))
      (poisson_nn (by positivity) _) (by positivity)
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  rw [poisson_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (quad_term_upper hb (by omega : 2*i < r) (by omega : n=s+r+2*i+(j-2*i))).trans
  exact mul_le_mul (poisson_choose_upper (by omega) _) (poisson_choose_upper (by omega) _)
    (by positivity) (poisson_nn (by positivity) _)

end Patterns.Weighted.AxisFlow
