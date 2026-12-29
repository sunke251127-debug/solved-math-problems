import Patterns.AxisFlowEdgeFactorial

/-!
# Keeping one multiplicative error through the sum

A downward change of both rates by the same
relative amount costs at most the degree times
that amount, even at the endpoint of the support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {P K J p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R A B C : ℝ} {f g : Coeffs}

theorem mixed_loss (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ E) (hu : E ≤ 1)
    (ha : (1-E)*x ≤ A) (hb : (1-E)*y ≤ B) (ht : (j:ℝ)*E ≤ L) :
    (1-L)*edgeMixed x y j ≤ edgeMixed A B j := by
  rw [mixed_eq,mixed_eq,mul_sum]
  apply sum_le_sum
  intro i hi
  have hn := mem_range.mp hi
  have hh : (↑(i+(j-2*i)):ℝ)*E ≤ L :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : i+(j-2*i) ≤ j)) he).trans ht
  have hp : 0 ≤ 1-E := sub_nonneg.mpr hu
  have hl := power_loss zero_le_one hu hh (le_refl ((1-E)*1))
  rw [one_pow,mul_one,mul_one,pow_add] at hl
  apply le_trans (mul_le_mul_of_nonneg_right hl
    (mul_nonneg (poisson_nn hx i) (poisson_nn hy (j-2*i))))
  rw [mul_mul_mul_comm,← poisson_mul,← poisson_mul]
  have hm := mul_nonneg hp hx
  have hk := mul_nonneg hp hy
  apply mul_le_mul _ _ (poisson_nn hk _) (poisson_nn (hm.trans ha) _)
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hm ha _) (by positivity)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hk hb _) (by positivity)

end Patterns.Weighted.AxisFlow
