import Patterns.DensityKernel

/-!
# A rational trial radius uniform in the pattern length

The p-th power of 1 − 40/(3p) is bounded from below by
its first value. The tangent inequality for a power avoids
estimates for the exponential function.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

variable {p : ℕ}

def trial (p : ℕ) : ℝ := 1-40/(3*p)

theorem trial_range (hp : 55 ≤ p) : 0 < trial p ∧ trial p < 1 := by
  have ht : (55:ℝ) ≤ p := by exact_mod_cast hp
  unfold trial
  constructor
  · rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  exact sub_lt_self _ (by positivity)

theorem power_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (n : ℕ) :
    a^n * (((n:ℝ)+1)*b - n*a) ≤ b^(n+1) := by
  have hb' := ha.trans hb
  induction n with
  | zero => simp
  | succ n ih =>
    have he : 0 ≤ a^n * ((n:ℝ)+1) * (b-a)^2 := by positivity
    rw [Nat.cast_succ,pow_succ a,pow_succ b (n+1)]
    linarith only [he,mul_le_mul_of_nonneg_right ih hb']

theorem trial_step (hp : 55 ≤ p) : trial p ^ p ≤ trial (p+1) ^ (p+1) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : trial p ≤ trial (p+1) := by
    unfold trial
    rw [Nat.cast_succ]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by linarith)) _
  have ht := power_tangent (trial_range hp).1.le he p
  rwa [show ((p:ℝ)+1)*trial (p+1)-p*trial p=1 by
    unfold trial
    rw [Nat.cast_succ]
    field_simp
    <;> ring,mul_one] at ht

theorem trial_lower (hp : 55 ≤ p) : (1:ℝ)/4600000 ≤ trial p ^ p := by
  induction p,hp using Nat.le_induction with
  | base => norm_num [trial]
  | succ p hp ih => exact ih.trans (trial_step hp)

end Patterns.Weighted.AxisPressure
