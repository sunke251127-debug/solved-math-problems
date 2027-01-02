import Patterns.AxisFlowInverseStep

/-!
# Ordering two reversed columns with different arguments

If the squared half-index times the reciprocal activity
does not decrease, every coefficient after normalization
by the half-index is ordered. The reciprocal activity
itself may be smaller in the longer column.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {l i M m r j : ℕ} {x y u : ℝ}

theorem term_scale (hm : m ≤ l) (hx : 0 ≤ x) (hy : x ≤ y)
    (h : ((m:ℝ)+1)^2*y ≤ ((l:ℝ)+1)^2*x) (i : ℕ) :
    ((l:ℝ)+1)*(oddCoeff m i*y^i) ≤ ((m:ℝ)+1)*(oddCoeff l i*x^i) := by
  have hy' := hx.trans hy
  induction i with
  | zero => rw [odd_coeff_zero,odd_coeff_zero,pow_zero,pow_zero,mul_one,mul_one,mul_comm]
  | succ i ih =>
    by_cases hi : i ≤ m
    · have hl := hi.trans hm
      have hi' : (i:ℝ)+1 ≤ m+1 := by exact_mod_cast (Nat.add_le_add_right hi 1)
      have hn := mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hi' 2)) hy'
      have hu : (((m:ℝ)+1)^2-((i:ℝ)+1)^2)*y ≤ (((l:ℝ)+1)^2-((i:ℝ)+1)^2)*x := by
        linarith only [h,mul_le_mul_of_nonneg_left hy (sq_nonneg ((i:ℝ)+1))]
      have ht := mul_le_mul ih hu hn (mul_nonneg (by positivity)
        (mul_nonneg (odd_coeff_nn _ _) (pow_nonneg hx _)))
      apply le_of_mul_le_mul_right _ (show 0 < (2*(i:ℝ)+3)*(2*i+2) by positivity)
      rw [mul_assoc,mul_assoc ((m:ℝ)+1),odd_term_next y hi,odd_term_next x hl]
      linarith only [ht]
    have he : oddCoeff m (i+1) = 0 := by
      rw [oddCoeff,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    rw [he,zero_mul,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (odd_coeff_nn _ _) (pow_nonneg hx _))

theorem inverse_scale (hm : m ≤ l) (hx : 0 ≤ x) (hy : x ≤ y)
    (h : ((m:ℝ)+1)^2*y ≤ ((l:ℝ)+1)^2*x) :
    ((l:ℝ)+1)*Slope.odd y m ≤ ((m:ℝ)+1)*Slope.odd x l := by
  rw [← (inverse_sum y m (show m < l+1 by omega)).2,
    ← (inverse_sum x l (Nat.lt_succ_self l)).2,mul_sum,mul_sum]
  exact sum_le_sum fun i _ => term_scale hm hx hy h i

end Patterns.Weighted.AxisFlow
