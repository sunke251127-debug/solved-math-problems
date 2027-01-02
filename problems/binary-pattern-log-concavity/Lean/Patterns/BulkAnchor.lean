import Patterns.BulkWeight
import Patterns.BulkExponential

/-!
# An exponential lower support for the prefactor

Use the point y = 12, a = 0.68. The three factors only require
the elementary tangent inequality exp (u-1) ≥ u.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real

def anchor : ℝ := 0.68 / (12*11.32^2)
def shift (y a : ℝ) := (1-0.68/a) + (1-y/12) + 2*(1-(y-a)/11.32)

private lemma tangent {r t : ℝ} (ht : 0 < t) : r * exp (1-r/t) ≤ t := by
  have h : r/t ≤ exp (r/t-1) := by linarith only [add_one_le_exp (r/t-1)]
  rw [← neg_sub, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm t]
  exact (div_le_iff₀ ht).mp h

private lemma inverse {b t : ℝ} (ht : 0 < t) (hb : 0 < b) :
    1/b * exp (1-t/b) ≤ 1/t := by
  have hh := tangent (r := t) hb
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hb, one_div, inv_mul_eq_div, le_div_iff₀ ht,
    mul_comm]
  exact hh

theorem support {y a : ℝ} (ha : 0 < a) (hy : a < y) :
    anchor * exp (shift y a) ≤ factor y a := by
  have hy' := ha.trans hy
  have h₁ := tangent (r := 0.68) ha
  have h₂ := inverse hy' (by norm_num : (0:ℝ) < 12)
  have h₃ := inverse (sub_pos.mpr hy) (by norm_num : (0:ℝ) < 11.32)
  have h₄ := mul_le_mul h₁ h₂ (by positivity) ha.le
  have h₅ := mul_le_mul h₄ (pow_le_pow_left₀ (by positivity) h₃ 2)
    (sq_nonneg _) (by positivity)
  unfold shift anchor factor
  rw [exp_add,exp_add,show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_nat_mul]
  have hd := sub_pos.mpr hy
  convert h₅ using 1
  · ring
  · field_simp

theorem at_anchor : 72 < anchor * exp 12.001 := by
  have he := pow_le_pow_left₀ (by norm_num) e_lower.le 12
  rw [← exp_nat_mul] at he
  have hi := mul_le_mul he (add_one_le_exp 0.001) (by norm_num) (exp_pos _).le
  rw [← exp_add,show ↑(12:ℕ)*(1:ℝ)+0.001 = 12.001 by norm_num] at hi
  unfold anchor
  linarith only [hi]

end Patterns.Density.Barrier
