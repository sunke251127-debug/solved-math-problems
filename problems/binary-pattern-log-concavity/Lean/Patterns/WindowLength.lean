import Patterns.WindowRatio

/-! Increasing the extra length decreases the determinant correction. -/

noncomputable section
namespace Patterns.Weighted.Window

variable (m t : Model)

theorem mass_mono (hp : m.p ≤ t.p) (he : m.boundary=t.boundary) (hz : m.z=t.z)
    (j : ℕ) : mass m j ≤ mass t j := by
  have ht : 0 ≤ t.p := zero_le_one.trans t.hp
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [mass]
    | 1 => simp [mass,he,hp]
    | j+2 =>
      rw [mass,mass,hz]
      exact add_le_add (mul_le_mul hp (ih (j+1) (by omega)) (mass_pos _ _).le ht)
        (mul_le_mul_of_nonneg_left (ih j (by omega)) t.hz)

theorem scaled_mass (hp : m.p ≤ t.p) (he : m.boundary=t.boundary) (hz : m.z=t.z)
    (j : ℕ) (hj : 2 ≤ j) : t.p * mass m j ≤ m.p * mass t j := by
  have ha : 0 ≤ m.p := zero_le_one.trans m.hp
  have ht : 0 ≤ t.p := ha.trans hp
  have hq : 0 ≤ m.p*t.p-t.z := by
    have h := one_le_mul_of_one_le_of_one_le m.hp t.hp
    linarith [t.hz']
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => omega
    | 2 =>
      norm_num [mass,hz,he]
      linarith only [mul_nonneg (sub_nonneg.mpr hp) hq]
    | 3 =>
      norm_num [mass,hz,he]
      linarith only [mul_nonneg (sub_nonneg.mpr hp)
        (add_nonneg (mul_nonneg (mul_nonneg ha ht) (add_nonneg ha ht))
          (mul_nonneg t.hb hq))]
    | j+4 =>
      conv_lhs => rw [mass,hz]
      conv_rhs => rw [mass]
      have h1 := mul_le_mul hp (ih (j+3) (by omega) (by omega))
        (mul_nonneg ht (mass_pos _ _).le) ht
      have h2 := mul_le_mul_of_nonneg_left (ih (j+2) (by omega) (by omega)) t.hz
      linarith only [h1,h2]

theorem plain_length (hp : m.p ≤ t.p) (he : m.boundary=t.boundary) (hz : m.z=t.z)
    (j : ℕ) : plainSize t j ≤ plainSize m j := by
  unfold plainSize
  rw [hz]
  exact div_le_div_of_nonneg_left (pow_nonneg t.hz _) (sq_pos_of_pos (mass_pos _ _))
    (pow_le_pow_left₀ (mass_pos _ _).le (mass_mono m t hp he hz j) _)

theorem edge_length (hp : m.p ≤ t.p) (he : m.boundary=t.boundary) (hz : m.z=t.z)
    (j : ℕ) (hj : 2 ≤ j) : edgeSize t j ≤ edgeSize m j := by
  have ha : 0 < m.p := zero_lt_one.trans_le m.hp
  have ht : 0 ≤ t.p := ha.le.trans hp
  have he' : 0 ≤ m.p+1-t.z := by linarith [t.hz']
  have hs : m.p * (t.p+1-t.z) ≤ t.p * (m.p+1-t.z) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr t.hz')]
  have hh := mul_le_mul (scaled_mass m t hp he hz j hj) (mass_mono m t hp he hz j)
    (mass_pos _ _).le (mul_nonneg ha.le (mass_pos _ _).le)
  have h1 := mul_le_mul_of_nonneg_right hs (sq_nonneg (mass m j))
  have h2 := mul_le_mul_of_nonneg_left hh he'
  unfold edgeSize
  rw [hz,div_le_div_iff₀ (sq_pos_of_pos (mass_pos _ _)) (sq_pos_of_pos (mass_pos _ _)),
    mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg t.hz _)
  apply le_of_mul_le_mul_left _ ha
  linarith only [h1,h2]

end Patterns.Weighted.Window
