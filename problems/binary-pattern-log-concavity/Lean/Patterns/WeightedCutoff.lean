import Patterns.TwoRun

/-! Column constants for weighted two-run models. The two integer shifts
encode the boundary and the factorial degree in pattern-families.md.
These results concern the constants themselves. No finite-row inequality
is assumed or asserted here. -/

noncomputable section
namespace Patterns.Weighted

/-- The four orientations use (boundary,rowShift,degreeShift) equal to
(1,1,0), (1,0,0), (0,0,0), (0,0,1) respectively. The default upper
bound on the activity is one. The count and its leading term need no such bound. -/
structure Model (Z : ℝ := 1) where
  p : ℝ
  z : ℝ
  boundary : ℝ
  rowShift : ℕ
  degreeShift : ℕ
  hp : 1 ≤ p
  hz : 0 ≤ z
  hz' : z ≤ Z
  hb : 0 ≤ boundary

variable {Z : ℝ} (m : Model Z)

/-- Weighted total tiling mass, including the boundary term. -/
def mass : ℕ → ℝ
  | 0 => 1
  | 1 => m.p + m.boundary
  | j+2 => m.p * mass (j+1) + m.z * mass j

theorem mass_pos (j : ℕ) : 0 < mass m j := by
  have hp : 0 < m.p := lt_of_lt_of_le zero_lt_one m.hp
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [mass]
    | 1 => exact add_pos_of_pos_of_nonneg hp m.hb
    | i+2 =>
      rw [mass]
      exact add_pos_of_pos_of_nonneg (mul_pos hp (ih (i+1) (by omega)))
        (mul_nonneg m.hz (ih i (by omega)).le)

theorem mass_step (j : ℕ) : mass m j ≤ mass m (j+1) := by
  cases j with
  | zero => simpa [mass] using m.hp.trans (le_add_of_nonneg_right m.hb)
  | succ j =>
    change mass m (j+1) ≤ mass m (j+2)
    rw [mass]
    exact (le_mul_of_one_le_left (mass_pos m (j+1)).le m.hp).trans
      (le_add_of_nonneg_right (mul_nonneg m.hz (mass_pos m j).le))

-- Only the two-step contraction and the ensuing minimization use z ≤ 1.
theorem mass_two (m : Model) (j : ℕ) : 2 * m.z * mass m j ≤ mass m (j+2) := by
  have h1 := mul_le_of_le_one_left (mass_pos m j).le m.hz'
  have h2 := (mass_step m j).trans (le_mul_of_one_le_left (mass_pos m (j+1)).le m.hp)
  rw [mass]
  linarith only [h1, h2]

/-- The determinant is a geometric progression even at zero weight. -/
theorem cassini (j : ℕ) :
    mass m (j+1)^2 - mass m j * mass m (j+2) =
      (-m.z)^j * (m.boundary * (m.p + m.boundary) - m.z) := by
  induction j with
  | zero => simp [mass]; ring
  | succ j ih =>
    change mass m (j+2)^2 - mass m (j+1) * mass m (j+3) =
      (-m.z)^(j+1) * _
    rw [pow_succ (-m.z) j, mul_right_comm ((-m.z)^j), ← ih]
    rw [show mass m (j+3) = m.p * mass m (j+2) + m.z * mass m (j+1) by rw [mass],
        show mass m (j+2) = m.p * mass m (j+1) + m.z * mass m j by rw [mass]]
    ring

/-- The mass determinant at the actual tiling index r = k + rowShift. -/
def det (k : ℕ) : ℝ :=
  (-m.z)^(k + m.rowShift - 1) * (m.boundary * (m.p + m.boundary) - m.z)

theorem det_eq (k : ℕ) (hk : 1 ≤ k) :
    det m k = mass m (k+m.rowShift)^2 -
      mass m (k-1+m.rowShift) * mass m (k+1+m.rowShift) := by
  have h := cassini m (k+m.rowShift-1)
  rw [show k+m.rowShift-1+1 = k+m.rowShift by omega,
      show k+m.rowShift-1+2 = k+1+m.rowShift by omega] at h
  rw [show k-1+m.rowShift = k+m.rowShift-1 by omega]
  exact h.symm

private theorem det_step (k : ℕ) (hk : 1 ≤ k) :
    det m (k+1) = -m.z * det m k := by
  unfold det
  rw [show k+1+m.rowShift-1 = k+m.rowShift-1+1 by omega, pow_succ]
  ring

/-- The limit of the gap scaled by the column degree plus one. -/
def gamma (k : ℕ) : ℝ :=
  1 + ((k : ℝ) + m.degreeShift) * det m k / mass m (k+m.rowShift)^2

/-- The scale correction for G. Set c=0 for G-hat, c=degreeShift for G. -/
def scale (c : ℝ) (k : ℕ) : ℝ := ((k : ℝ)+1) / ((k : ℝ)+1+c)

def column (c : ℝ) (k : ℕ) : ℝ := scale c k * gamma m k

def cutoff (c : ℝ) (K : ℕ) : ℝ := min (column m c K) (column m c (K+1))

private theorem scale_pos {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 < scale c k := by
  unfold scale
  positivity

private theorem scale_step {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    scale c k ≤ scale c (k+1) := by
  unfold scale
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  push_cast
  linarith only [hc]

private theorem scale_ratio {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (k : ℕ)
    (hk : 1 ≤ k) : 3 * scale c (k+2) ≤ 4 * scale c k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold scale
  push_cast
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hk', hc', mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc,
    sq_nonneg (k : ℝ)]

section UnitInterval
variable (m : Model)

private def coeff (c : ℝ) (k : ℕ) : ℝ :=
  scale c k * ((k : ℝ) + m.degreeShift) / mass m (k+m.rowShift)^2

private theorem coeff_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ coeff m c k := by
  have h := scale_pos hc k
  unfold coeff
  positivity

private theorem coeff_two {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (k : ℕ) (hk : 1 ≤ k) :
    coeff m c (k+2) * m.z^2 ≤ coeff m c k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let a := (k : ℝ) + m.degreeShift
  have ha : 1 ≤ a := le_add_of_le_of_nonneg hk' (Nat.cast_nonneg _)
  have h1 : scale c (k+2) * (a+2) ≤ 4 * (scale c k * a) := by
    calc
      _ ≤ scale c (k+2) * (3*a) := mul_le_mul_of_nonneg_left
          (by linarith only [ha]) (scale_pos hc _).le
      _ = (3 * scale c (k+2)) * a := by ring
      _ ≤ (4 * scale c k) * a := mul_le_mul_of_nonneg_right
          (scale_ratio hc hc' k hk) (by linarith only [ha])
      _ = _ := by ring
  let b := mass m (k+m.rowShift)
  let d := mass m (k+2+m.rowShift)
  have hb : 0 < b := mass_pos m _
  have hd : 0 < d := mass_pos m _
  have h2 : 2*m.z*b ≤ d := by
    dsimp [b,d]
    rw [show k+2+m.rowShift = k+m.rowShift+2 by omega]
    exact mass_two m _
  have hz := m.hz
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2*m.z*b) h2
  have hscale := scale_pos hc k
  unfold coeff
  rw [div_mul_eq_mul_div, show ((k+2 : ℕ) : ℝ) + m.degreeShift = a+2 by
    dsimp [a]; push_cast; ring]
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hb)).2
  change scale c (k+2) * (a+2) * m.z^2 * b^2 ≤ scale c k * a * d^2
  calc
    _ ≤ 4 * (scale c k * a) * m.z^2 * b^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (sq_nonneg _)
    _ = scale c k * a * (2*m.z*b * (2*m.z*b)) := by ring
    _ ≤ _ := by rw [sq d]; exact mul_le_mul_of_nonneg_left hsq
                   (mul_nonneg hscale.le (by linarith only [ha]))

private theorem column_eq (c : ℝ) (k : ℕ) :
    column m c k = scale c k + coeff m c k * det m k := by
  unfold column gamma coeff
  ring

/-- The third of any three consecutive limits is at least their initial pair minimum. -/
theorem cutoff_step {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (k : ℕ) (hk : 1 ≤ k) :
    cutoff m c k ≤ column m c (k+2) := by
  have hdet : det m (k+2) = m.z^2 * det m k := by
    rw [det_step m (k+1) (by omega), det_step m k hk]
    ring
  unfold cutoff
  rcases le_total (det m k) 0 with hn | hn
  · apply (min_le_left _ _).trans
    rw [column_eq, column_eq, hdet, ← mul_assoc (coeff m c (k+2))]
    exact add_le_add ((scale_step hc k).trans (scale_step hc (k+1)))
      (mul_le_mul_of_nonpos_right (coeff_two m hc hc' k hk) hn)
  · apply (min_le_right _ _).trans
    rw [column_eq, column_eq, det_step m k hk, hdet]
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (coeff_nonneg m hc (k+1))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.hz) hn)
    have h₂ := mul_nonneg (coeff_nonneg m hc (k+2)) (mul_nonneg (sq_nonneg m.z) hn)
    exact add_le_add (scale_step hc (k+1)) (h₁.trans h₂)

/-- It suffices to compare the first two retained columns. -/
theorem cutoff_le_column {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (K k : ℕ)
    (hK : 1 ≤ K) (hk : K ≤ k) : cutoff m c K ≤ column m c k := by
  have h : cutoff m c K ≤ cutoff m c k := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply ih.trans
      exact le_min (min_le_right _ _) (cutoff_step m hc hc' j (by omega))
  exact h.trans (min_le_left _ _)

/-- Sharp minimum among all the column limits. Both scale choices are included. -/
theorem cutoff_isLeast {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (K : ℕ) (hK : 1 ≤ K) :
    IsLeast {v : ℝ | ∃ k : ℕ, K ≤ k ∧ column m c k = v} (cutoff m c K) := by
  constructor
  · unfold cutoff
    rcases le_total (column m c K) (column m c (K+1)) with h | h
    · exact ⟨K, le_rfl, (min_eq_left h).symm⟩
    · exact ⟨K+1, by omega, (min_eq_right h).symm⟩
  · rintro v ⟨k, hk, rfl⟩
    exact cutoff_le_column m hc hc' K k hK hk

end UnitInterval

end Patterns.Weighted
