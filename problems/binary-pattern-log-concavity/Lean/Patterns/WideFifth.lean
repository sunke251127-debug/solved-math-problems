import Patterns.WideGate

/-! The later odd candidate in type I can beat the earlier one only
after ordinary log-concavity has already failed in the fixed-column limit. -/

noncomputable section
namespace Patterns.Weighted
variable {Z : ℝ} (m : Model Z)

private theorem bound_activity {p z : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ thirdTest p z 2) :
    z < 10*p^2 := by
  by_contra! hz
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
  have h₁ : p^2*(p+1)+(2*p+1)*z ≤ (7/2)*p*z := by
    nlinarith only [mul_le_mul_of_nonneg_right hz (show 0 ≤ p+1 by positivity),
      mul_le_mul_of_nonneg_right hp hz'.le, mul_pos hp' hz']
  have h₂ : 7*p^2 < z-p-1 := by nlinarith only [hz, hp]
  unfold thirdTest at ht
  nlinarith only [ht, pow_le_pow_left₀ (by positivity) h₁ 2,
    mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos hz'), mul_pos (sq_pos_of_pos hp') (sq_pos_of_pos hz')]

private theorem fifth_growth (he : m.boundary = 1) (hl : m.z ≤ 10*m.p^2) :
    43*(m.z*mass m 3) ≤ 30*mass m 5 := by
  have h₁ : mass m 3 ≤ 3*m.p*mass m 2 := by
    apply (mass_odd_upper m 1).trans
    apply mul_le_mul_of_nonneg_right _ (mass_pos m 2).le
    rw [he, Nat.cast_one]
    linarith only [m.hp]
  have h₃ := mul_le_mul_of_nonneg_left h₁ m.hz
  have h₄ := mul_le_mul_of_nonneg_right hl (mass_pos m 3).le
  rw [mass.eq_3 m 3, mass.eq_3 m 2]
  nlinarith only [h₃,h₄]

theorem fifth_pos (he : m.boundary=1) (hs : m.rowShift=1) (hd : m.degreeShift=0)
    (ht : 0 ≤ thirdTest m.p m.z 2) : 0 < gamma m 4 := by
  have hl := bound_activity m.hp ht
  have h₁ := fifth_growth m he hl.le
  have h₂ : 0 ≤ mass m 3^2 - 2*m.z^2*(m.z-m.p-1) := by
    have hx := third_eq m he 2 (by omega)
    rw [numerator,det,hs,hd,he] at hx
    norm_num at hx
    linarith only [hx, ht]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg m.z)
  have h₄ := pow_le_pow_left₀ (show 0 ≤ 43*(m.z*mass m 3) from
    mul_nonneg (by norm_num) (mul_nonneg m.hz (mass_pos m 3).le)) h₁ 2
  rw [gamma_pos_iff, numerator,det,hs,hd,he]
  norm_num
  nlinarith only [h₃,h₄, sq_pos_of_pos (mass_pos m 5)]

end Patterns.Weighted
