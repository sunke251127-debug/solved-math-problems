import Patterns.AxisFlowPackSupport

/-!
# From a bit comparison to a real inequality

The bound on the degree is checked numerically for
each polynomial. The argument is valid at every
nonnegative real input, including the origin.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

variable {p q : Polynomial ℕ} {B w n i : ℕ} {x : ℝ}

theorem eval_real (hb : 0 < B) (h : p.eval B < B^n) (x : ℝ) :
    p.eval₂ (Nat.castRingHom ℝ) x = ∑ i ∈ range n, (p.coeff i:ℝ)*x^i := by
  rw [eval₂_eq_sum]
  exact Polynomial.sum_eq_of_subset (fun i a : ℕ => (a:ℝ)*x^i)
    (fun _ => by simp) (support_lt hb h)

theorem real_comparison (hx : 0 ≤ x) (hp : p.eval 1 < 2^w) (hq : q.eval 1 < 2^w)
    (hp' : p.eval (base w) < (base w)^n) (hq' : q.eval (base w) < (base w)^n)
    (ht : check w n (p.eval (base w)) (q.eval (base w)) = true) :
    q.eval₂ (Nat.castRingHom ℝ) x ≤ p.eval₂ (Nat.castRingHom ℝ) x := by
  have hb : 0 < base w := Nat.lt_of_le_of_lt (Nat.zero_le _) (guard_lt w)
  rw [eval_real hb hq',eval_real hb hp']
  rw [eval_digits hb hp',eval_digits hb hq'] at ht
  apply Finset.sum_le_sum
  intro i hi
  have hk := compare_digits (f:=p.coeff) (g:=q.coeff) (fun j _ => coeff_lt hp j)
    (fun j _ => coeff_lt hq j) ht (mem_range.mp hi)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (pow_nonneg hx i)

end Packed
end Patterns.Weighted.AxisFlow
