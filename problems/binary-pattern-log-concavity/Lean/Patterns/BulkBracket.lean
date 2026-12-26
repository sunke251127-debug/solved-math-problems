import Patterns.BulkExponential

/-!
# A rational test radius for the upper bound

For p ≥ 300000 and x₀ = 1 - 12.013/p we have
1/164980 ≤ x₀^p ≤ 1/160000. Only two bounds on the
exponential are needed, independent of p.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real

def testRadius (p : ℕ) := 1 - 12.013 / (p:ℝ)

private theorem twelve : 160000 ≤ exp 12 := by
  have ht := pow_le_pow_left₀ (by norm_num) e_lower.le 12
  rw [← exp_nat_mul] at ht
  norm_num at ht ⊢
  linarith only [ht]

private theorem upper : exp 12.0135 ≤ 164980 := by
  have he : exp 1 ≤ 2.71829 := by
    apply le_trans (exp_bound' zero_le_one le_rfl (by decide : 0 < 10))
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₁ : exp 0.0135 ≤ 1.0136 := by
    apply le_trans (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 4))
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have ht := mul_le_mul (pow_le_pow_left₀ (exp_pos _).le he 12) h₁ (exp_pos _).le
    (by norm_num)
  rw [← exp_nat_mul,← exp_add,show ↑(12:ℕ)*(1:ℝ)+0.0135 = 12.0135 by norm_num] at ht
  linarith only [ht]

variable {p : ℕ}

theorem test_mem (hp : 300000 ≤ p) : 0 < testRadius p ∧ testRadius p < 1 := by
  have hi : (300000:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : 0 < (p:ℝ) := by linarith
  unfold testRadius
  exact ⟨sub_pos.mpr ((div_lt_one hp').mpr (by linarith)),sub_lt_self _ (by positivity)⟩

theorem test_powers (hp : 300000 ≤ p) :
    1/164980 ≤ testRadius p ^ p ∧ testRadius p ^ p ≤ 1/160000 := by
  have hi : (300000:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : 0 < (p:ℝ) := by linarith
  have hx := (test_mem hp).1
  constructor
  · have he : (p:ℝ)*(1/testRadius p-1) ≤ 12.0135 := by
      rw [show 1/testRadius p-1 = (1-testRadius p)/testRadius p by field_simp]
      field_simp
      unfold testRadius
      field_simp
      linarith only [hi]
    have hh := pow_le_pow_left₀ (by positivity) (show 1/testRadius p ≤
      exp (1/testRadius p-1) by linarith only [add_one_le_exp (1/testRadius p-1)]) p
    rw [← exp_nat_mul,div_pow,one_pow] at hh
    have hu := hh.trans ((exp_le_exp.mpr he).trans upper)
    rw [div_le_iff₀ (by positivity)] at hu ⊢
    linarith only [hu]
  · have hl := pow_le_pow_left₀ hx.le (show testRadius p ≤ exp (testRadius p-1) by
      linarith only [add_one_le_exp (testRadius p-1)]) p
    rw [← exp_nat_mul,show (p:ℝ)*(testRadius p-1) = -12.013 by
      unfold testRadius; field_simp; ring,exp_neg] at hl
    have he := twelve.trans (exp_le_exp.mpr (by norm_num : (12:ℝ) ≤ 12.013))
    exact hl.trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) he)

end Patterns.Density.Barrier
