import Patterns.AxisPressureLoss

/-!
# Uniform bounds on the exponential tail of the loss

After multiplication by the square of the score plus one,
the geometric term is already decreasing at exponent 280.
All ratios used in this range are at most 27/28.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

variable {n j : ℕ} {q a : ℝ}

theorem monomial_le (hq : 0 ≤ q) (hq' : q ≤ 27/28) (hn : 280 ≤ n) :
    (n:ℝ)^2*q^n ≤ 280^2*q^280 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hh : (280:ℝ) ≤ n := by exact_mod_cast hn
    have hl : ((n:ℝ)+1)^2*q ≤ (n:ℝ)^2 := by
      apply (mul_le_mul_of_nonneg_left hq' (sq_nonneg _)).trans
      nlinarith only [sq_nonneg ((n:ℝ)-280),hh]
    apply le_trans _ ih
    rw [Nat.cast_succ,pow_succ q n,mul_comm (q^n),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (pow_nonneg hq _)

theorem root_ceiling (ha : 0 < a) (ha' : a ≤ 27) : ratioRoot a ≤ 27/28 := by
  unfold ratioRoot
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem root_small (ha : 0 < a) (ha' : a ≤ 27) (hj : 279 ≤ j) :
    ratioRoot a ^ (j+1) ≤ 1/1000 := by
  obtain ⟨h₁,h₂⟩ := ratio_range ha
  apply (pow_le_pow_of_le_one h₁.le h₂.le (by omega : 280 ≤ j+1)).trans
  apply (pow_le_pow_left₀ h₁.le (root_ceiling ha ha') 280).trans
  rw [show (280:ℕ) = 70*4 by decide,pow_mul]
  norm_num

end Patterns.Weighted.AxisPressure
