import Patterns.WideSelector

/-! Clearing denominators for the ordinary log-concavity obstruction. -/

noncomputable section
namespace Patterns.Weighted
variable {Z : ℝ} (m : Model Z)

/-- Numerator of the fixed-column limit after multiplication by the mass squared. -/
def numerator (k : ℕ) : ℝ :=
  mass m (k+m.rowShift)^2 + ((k:ℝ)+m.degreeShift)*det m k

theorem numerator_eq (k : ℕ) : gamma m k * mass m (k+m.rowShift)^2 = numerator m k := by
  have hm := mass_pos m (k+m.rowShift)
  rw [gamma,numerator,add_mul,one_mul, div_mul_cancel₀ _ (by positivity)]

theorem gamma_nn_iff (k : ℕ) : 0 ≤ gamma m k ↔ 0 ≤ numerator m k := by
  rw [← numerator_eq, mul_nonneg_iff_left_nonneg_of_pos (sq_pos_of_pos (mass_pos _ _))]

theorem gamma_pos_iff (k : ℕ) : 0 < gamma m k ↔ 0 < numerator m k := by
  rw [← numerator_eq, mul_pos_iff_of_pos_right (sq_pos_of_pos (mass_pos _ _))]

theorem mass_pair_lower (r : ℕ) : m.z * mass m r ≤ mass m (r+2) := by
  rw [mass]
  exact le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans m.hp) (mass_pos _ _).le)

private theorem even_first {p z : ℝ} (hp : 1 ≤ p) (hz : 0 ≤ z) :
    8*z*(p+1-z) ≤ (p*(p+1)+z)^2 := by
  have h : p+1+z ≤ p*(p+1)+z := by nlinarith
  nlinarith only [sq_nonneg (p+1-3*z), pow_le_pow_left₀ (by positivity) h 2]

theorem even_initial_pos (he : m.boundary=1) (k : ℕ)
    (hk : ((k:ℝ)+m.degreeShift) ≤ 4) (hr : k+m.rowShift=2 ∨ k+m.rowShift=4) :
    0 < gamma m k := by
  have h₁ : 8*m.z*(m.p+1-m.z) ≤ mass m 2^2 := by
    simpa [mass,he] using even_first m.hp m.hz
  have hd : mass m (k+m.rowShift)^2 + 8*det m k ≥ 0 := by
    rcases hr with h|h
    · rw [det,h,he]
      norm_num
      linarith only [h₁]
    · have h₂ := pow_le_pow_left₀ (mul_nonneg m.hz (mass_pos m 2).le)
        (mass_pair_lower m 2) 2
      rw [det,h,he]
      norm_num
      nlinarith only [h₂,mul_le_mul_of_nonneg_left h₁ (sq_nonneg m.z)]
  rw [gamma_pos_iff, numerator]
  have ht := sq_pos_of_pos (mass_pos m (k+m.rowShift))
  have ha : 0 ≤ (k:ℝ)+m.degreeShift := by positivity
  rcases le_total 0 (det m k) with h|h
  · exact add_pos_of_pos_of_nonneg ht (mul_nonneg ha h)
  · nlinarith only [ht,hd, mul_le_mul_of_nonpos_right hk h]

/-- The cubic comparison at r = 3. Here s is two in I and three in II. -/
def thirdTest (p z s : ℝ) := (p^2*(p+1)+(2*p+1)*z)^2 - s*z^2*(z-p-1)

theorem third_eq (he : m.boundary=1) (k : ℕ) (hr : k+m.rowShift=3) :
    numerator m k = thirdTest m.p m.z ((k:ℝ)+m.degreeShift) := by
  rw [numerator,det,hr,thirdTest]
  norm_num [mass,he]
  ring

theorem first_eq (he : m.boundary=1) (hs : m.rowShift=0) (hd : m.degreeShift=0) :
    numerator m 1 = (m.p+1)*(m.p+2)-m.z := by
  norm_num [numerator,det,hs,hd,mass,he]
  ring

end Patterns.Weighted
