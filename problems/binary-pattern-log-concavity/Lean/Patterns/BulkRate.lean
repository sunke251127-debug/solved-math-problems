import Patterns.BulkBinet

/-! A uniform exponential lower bound on the loss of every odd column. -/

noncomputable section
namespace Patterns.Density.Barrier
open Real Weighted.Switch

variable {t : ℝ}

private lemma radical {s : ℝ} (hs : 0 < s) :
    large (s^2) ≤ s*(1 + 1/(2*s) + (1/(2*s))^2/2) := by
  have hd : disc (s^2) ≤ 2*s + 1/(4*s) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [show disc (s^2)^2 = 1+4*s^2 from sq_sqrt (by positivity)]
    field_simp
    linarith
  unfold large
  field_simp at hd ⊢
  linarith only [hd]

theorem ratio (ht : 0 < t) : exp (-(1/√t)) ≤ t / large t ^ 2 := by
  have hs := Real.sqrt_pos.mpr ht
  have hl : 0 < large t := by unfold large disc; positivity
  have he := (radical hs).trans
    (mul_le_mul_of_nonneg_left (exp_two_terms (by positivity)) hs.le)
  rw [sq_sqrt ht.le] at he
  have hh := pow_le_pow_left₀ hl.le he 2
  rw [mul_pow,sq_sqrt ht.le,← exp_nat_mul,
    show ↑(2:ℕ)*(1/(2*√t)) = 1/√t by push_cast; ring] at hh
  rw [exp_neg,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (exp_pos _),mul_comm]
  exact hh

theorem odd_loss (ht : 0 < t) {j : ℕ} (ho : j%2 = 1) :
    4 * exp (-(((j:ℝ)+1)/√t)) ≤ loss j t := by
  apply le_trans _ (odd_lower ht ho)
  have hh := pow_le_pow_left₀ (exp_pos _).le (ratio ht) (j+1)
  rw [← exp_nat_mul,Nat.cast_add,Nat.cast_one,
    show ((j:ℝ)+1)*(-(1/√t)) = -(((j:ℝ)+1)/√t) by ring] at hh
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

end Patterns.Density.Barrier
