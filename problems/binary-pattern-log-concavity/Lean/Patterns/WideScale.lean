import Patterns.WideMass

/-! Uniform contraction criteria for both scales. The refined factor
(3k+4)/(3k+1) handles boundary patterns of length at least five. -/

noncomputable section
namespace Patterns.Weighted
variable {Z : ℝ} (m : Model Z)

/-- Scale factor multiplying the Cassini determinant before division by mass squared. -/
def weightFactor (c : ℝ) (k : ℕ) := scale c k * ((k:ℝ)+m.degreeShift)

def contracts (c : ℝ) (k : ℕ) : Prop :=
  weightFactor m c (k+2) * (m.z * mass m (k+m.rowShift))^2 ≤
    weightFactor m c k * mass m (k+m.rowShift+2)^2

theorem factor_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ weightFactor m c k := by
  unfold weightFactor scale
  positivity

theorem factor_ratio {c : ℝ} (hc : 0 ≤ c) (hd : c ≤ m.degreeShift) (k : ℕ) :
    weightFactor m c (k+2) * (k:ℝ)^2 ≤ weightFactor m c k * ((k:ℝ)+1)^2 := by
  unfold weightFactor scale
  push_cast
  field_simp
  have hd' : 0 ≤ (m.degreeShift:ℝ)-c := sub_nonneg.mpr hd
  have h₁ : 0 ≤ (2*((m.degreeShift:ℝ)-c)+1)*(k:ℝ)^3 := by positivity
  have h₂ : 0 ≤ (3*((m.degreeShift:ℝ)-c)+6*m.degreeShift+4)*(k:ℝ)^2 := by positivity
  have h₃ : 0 ≤ (3*c*m.degreeShift+c+10*m.degreeShift+3)*(k:ℝ)+
      c*m.degreeShift+3*m.degreeShift := by positivity
  linear_combination h₁ + h₂ + h₃

private theorem squeeze {A B x y v u : ℝ} (hA : 0 ≤ A) (hb : 0 < u)
    (hx : 0 ≤ x) (hy : 0 ≤ v) (h : B*u^2 ≤ A*v^2) (hr : v*x ≤ u*y) :
    B*x^2 ≤ A*y^2 := by
  have ht := pow_le_pow_left₀ (mul_nonneg hy hx) hr 2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x),
    mul_le_mul_of_nonneg_left ht hA]

theorem contract_by_ratio {c : ℝ} (hc : 0 ≤ c) (hd : c ≤ m.degreeShift)
    (k : ℕ) (hk : 1 ≤ k)
    (hr : ((k:ℝ)+1)*(m.z*mass m (k+m.rowShift)) ≤ k*mass m (k+m.rowShift+2)) :
    contracts m c k := by
  exact squeeze (factor_nonneg m hc k) (by exact_mod_cast hk)
    (mul_nonneg m.hz (mass_pos m _).le) (by positivity) (factor_ratio m hc hd k) hr

theorem contract_refined (hd : m.degreeShift=0) (k : ℕ) (hk : 1 ≤ k)
    (hr : (3*(k:ℝ)+4)*(m.z*mass m (k+m.rowShift)) ≤
      (3*(k:ℝ)+1)*mass m (k+m.rowShift+2)) :
    contracts m 0 k := by
  have hf (i : ℕ) : weightFactor m 0 i = i := by
    simp [weightFactor, scale, hd, div_self (show (i:ℝ)+1≠0 by positivity)]
  unfold contracts
  rw [hf,hf,Nat.cast_add,Nat.cast_ofNat]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact squeeze (Nat.cast_nonneg k) (by positivity) (mul_nonneg m.hz (mass_pos m _).le)
    (by positivity) (by nlinarith only [hk']) hr

end Patterns.Weighted
