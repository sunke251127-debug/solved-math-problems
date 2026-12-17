import Patterns.WeightedCutoff

/-! Growth on the negative Cassini parity for arbitrary activities.
No upper bound on z is assumed in the odd-index estimate. -/

noncomputable section
namespace Patterns.Weighted
variable {Z : ℝ} (m : Model Z)

theorem mass_odd_upper (i : ℕ) :
    mass m (2*i+1) ≤ (((i:ℝ)+1)*m.p+m.boundary)*mass m (2*i) := by
  induction i with
  | zero => simp [mass]
  | succ i ih =>
    have h := m.hp
    have hz := m.hz
    have hb := m.hb
    have hq : 0 ≤ ((i:ℝ)+1)*m.p+m.boundary := by positivity
    have hh : m.z*mass m (2*i) ≤ mass m (2*i+2) := by
      rw [mass]
      exact le_add_of_nonneg_left (mul_nonneg (by linarith) (mass_pos _ _).le)
    rw [show 2*(i+1)=2*i+2 by omega, show 2*i+2+1=2*i+1+2 by omega,
      mass.eq_3 m (2*i+1), Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_left ih hz, mul_le_mul_of_nonneg_left hh hq]

/-- Avoid division by z. The lower ratio is 1 + p/((i+1)p+boundary). -/
theorem mass_odd_growth (i : ℕ) :
    ((((i:ℝ)+1)*m.p+m.boundary)+m.p) * (m.z*mass m (2*i+1)) ≤
      (((i:ℝ)+1)*m.p+m.boundary) * mass m (2*i+1+2) := by
  have hp : 0 ≤ m.p := zero_le_one.trans m.hp
  have hb := m.hb
  have ht := mass_pos m (2*i+1)
  rw [mass.eq_3 m (2*i+1), show 2*i+1+1=2*i+2 by omega, mass.eq_3 m (2*i)]
  nlinarith only [mul_le_mul_of_nonneg_left (mass_odd_upper m i) (mul_nonneg hp m.hz),
    show 0 ≤ (((i:ℝ)+1)*m.p+m.boundary)*m.p^2*mass m (2*i+1) by positivity]

theorem mass_double_at (r : ℕ) (hz : m.z ≤ 2*m.p^2)
    (hd : mass m (r+1)^2 ≤ mass m r * mass m (r+2)) :
    2*(m.z*mass m (r+1)) ≤ mass m (r+1+2) := by
  have hp : 0 < m.p := zero_lt_one.trans_le m.hp
  have ha := mass_pos m r
  have hb := mass_pos m (r+1)
  suffices h : m.z*mass m (r+1) ≤ m.p*mass m (r+2) by
    rw [mass.eq_3 m (r+1)]
    linarith only [h]
  by_contra! h
  have hx : m.p*mass m (r+1) < m.z*mass m r := by
    apply lt_of_mul_lt_mul_right _ hb.le
    nlinarith only [mul_le_mul_of_nonneg_left hd hp.le, mul_lt_mul_of_pos_right h ha]
  rw [mass.eq_3 m r] at h
  nlinarith only [h, mul_lt_mul_of_pos_left hx hp, mul_le_mul_of_nonneg_right hz hb.le]

theorem mass_even_growth (k i : ℕ) (hi : k+m.rowShift=2*i+2) (hk : 1 ≤ k)
    (he : m.boundary ≤ 1) (hd : det m k < 0) :
    2*(m.z*mass m (k+m.rowShift)) ≤ mass m (k+m.rowShift+2) := by
  have hdet := hd
  rw [det_eq _ _ hk, hi, show k-1+m.rowShift=2*i+1 by omega,
    show k+1+m.rowShift=2*i+1+2 by omega] at hdet
  have hz : m.z ≤ m.boundary*(m.p+m.boundary) := by
    by_contra! ht
    rw [det, hi, show 2*i+2-1=2*i+1 by omega, pow_succ, pow_mul, neg_sq] at hd
    exact hd.not_ge (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr m.hz))
      (sub_nonpos.mpr ht.le))
  have hp := m.hp
  have hp' : 0 ≤ m.p := zero_le_one.trans hp
  have hb := m.hb
  have hl : m.z ≤ 2*m.p^2 := by
    nlinarith only [hz, he, hp, mul_le_of_le_one_left (add_nonneg hp' hb) he,
      mul_le_mul_of_nonneg_left hp hp']
  rw [hi]
  exact mass_double_at m (2*i+1) hl (sub_nonpos.mp hdet.le)

end Patterns.Weighted
