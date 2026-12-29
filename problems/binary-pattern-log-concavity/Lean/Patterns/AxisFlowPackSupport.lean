import Patterns.AxisFlowPackCompare

/-!
# Degree and size bounds from two evaluations

Nonnegative coefficients make the value at one
an upper bound for every digit. A separate upper
bound at the packing base controls the support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

variable {p q : Polynomial ℕ} {B w n i : ℕ} {x : ℝ}

theorem eval_term (p : Polynomial ℕ) (B i : ℕ) :
    p.coeff i*B^i ≤ p.eval B := by
  by_cases hi : i ∈ p.support
  · rw [eval_eq_sum,Polynomial.sum_def]
    exact Finset.single_le_sum (f:=fun k => p.coeff k*B^k)
      (fun _ _ => Nat.zero_le _) hi
  rw [notMem_support_iff.mp hi,zero_mul]
  exact Nat.zero_le _

theorem coeff_lt (h : p.eval 1 < 2^w) (i : ℕ) : p.coeff i < 2^w := by
  have hi := eval_term p 1 i
  rw [one_pow,mul_one] at hi
  exact hi.trans_lt h

theorem support_lt (hb : 0 < B) (h : p.eval B < B^n) : p.support ⊆ range n := by
  intro i hi
  have hc := Nat.pos_of_ne_zero (mem_support_iff.mp hi)
  apply mem_range.mpr
  by_contra! hn
  have he : B^i ≤ p.coeff i*B^i :=
    le_mul_of_one_le_left (Nat.zero_le _) hc
  exact h.not_ge ((Nat.pow_le_pow_right hb hn).trans (he.trans (eval_term p B i)))

theorem eval_digits (hb : 0 < B) (h : p.eval B < B^n) :
    p.eval B = encode B n p.coeff := by
  rw [eval_eq_sum,encode]
  exact Polynomial.sum_eq_of_subset (fun i a : ℕ => a*B^i)
    (fun _ => zero_mul _) (support_lt hb h)

end Packed
end Patterns.Weighted.AxisFlow
