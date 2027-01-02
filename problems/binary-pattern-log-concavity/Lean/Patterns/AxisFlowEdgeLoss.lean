import Patterns.AxisFlowEdgePoisson

/-!
# Passing a small change of rate through a factorial term

The inequality is one sided. Bernoulli's inequality
allows a linear error in the exponent, so there is
no need to bound an exponential function.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R : ℝ}

theorem power_loss (hy : 0 ≤ y) (he : E ≤ 1) (hm : (j:ℝ)*E ≤ L)
    (hx : (1-E)*y ≤ x) : (1-L)*y^j ≤ x^j := by
  have ht := one_add_mul_le_pow (by linarith only [he] : -2 ≤ -E) j
  have hh : 1-L ≤ (1-E)^j := by
    rw [sub_eq_add_neg (1:ℝ) E]
    linarith only [hm,ht]
  apply (mul_le_mul_of_nonneg_right hh (pow_nonneg hy j)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr he) hy) hx _

theorem factorial_bounds (hy : 0 ≤ y) (he : E ≤ 1) (hm : (j:ℝ)*E ≤ L)
    (hx : (1-E)*y ≤ x) (h : x^j ≤ (j.factorial:ℝ)*R ∧ (j.factorial:ℝ)*R ≤ y^j) :
    (1-L)*poissonTerm y j ≤ R ∧ R ≤ poissonTerm y j := by
  have hp : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [poissonTerm,← mul_div_assoc,div_le_iff₀ hp,le_div_iff₀ hp,mul_comm R]
  exact ⟨(power_loss hy he hm hx).trans h.1,h.2⟩

theorem factorial_upper (he : 0 ≤ E) (hu : R ≤ poissonTerm y j)
    (hr : 0 ≤ R) : (1-E)*R ≤ poissonTerm y j :=
  (mul_le_of_le_one_left hr (sub_le_self _ he)).trans hu

end Patterns.Weighted.AxisFlow
