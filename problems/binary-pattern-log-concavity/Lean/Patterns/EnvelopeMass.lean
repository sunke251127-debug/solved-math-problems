import Patterns.WidePair
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Changing both the activity and the pattern length.
The even boundary estimate is uniform over all nonnegative activities. -/

noncomputable section
namespace Patterns.Weighted

variable {Z Z' : ℝ} (m : Model Z) (b : Model Z')

private theorem scaled_mass_mono (hp : b.p ≤ m.p) (hb : b.boundary ≤ m.boundary)
    (hz : m.z ≤ b.z) (r : ℕ) :
    Real.sqrt m.z ^ r * mass b r ≤ Real.sqrt b.z ^ r * mass m r := by
  have ht := Real.sqrt_le_sqrt hz
  have hs := Real.sqrt_nonneg m.z
  have hu := Real.sqrt_nonneg b.z
  have hm := zero_le_one.trans m.hp
  have ha := zero_le_one.trans b.hp
  have hstep := mul_le_mul ht hp ha hu
  have mulZ : Real.sqrt m.z ^ 2 * b.z = Real.sqrt b.z ^ 2 * m.z := by
    rw [Real.sq_sqrt m.hz, Real.sq_sqrt b.hz, mul_comm]
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [mass]
    | 1 =>
      simp only [mass, pow_one]
      exact mul_le_mul ht (add_le_add hp hb) (add_nonneg ha b.hb) hu
    | i+2 =>
      have a := mul_le_mul hstep (ih (i+1) (by omega))
        (mul_nonneg (pow_nonneg hs _) (mass_pos b _).le) (mul_nonneg hu hm)
      have c := mul_le_mul_of_nonneg_left (ih i (by omega))
        (mul_nonneg (sq_nonneg (Real.sqrt m.z)) b.hz)
      rw [mulZ] at c
      rw [mass.eq_3 b i, mass.eq_3 m i]
      simp only [pow_succ]
      simp only [pow_succ] at a
      conv_lhs at c => rw [← mulZ]
      linarith only [a, c]

/-- Larger length, smaller activity and larger boundary can only reduce
the magnitude of the zero-boundary loss. Works even at activity zero. -/
theorem mass_loss_mono (hp : b.p ≤ m.p) (hb : b.boundary ≤ m.boundary)
    (hz : m.z ≤ b.z) (r : ℕ) :
    m.z^r / mass m r ^ 2 ≤ b.z^r / mass b r ^ 2 := by
  apply (div_le_div_iff₀ (sq_pos_of_pos (mass_pos m _)) (sq_pos_of_pos (mass_pos b _))).mpr
  have h := pow_le_pow_left₀
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg m.z) r) (mass_pos b r).le)
    (scaled_mass_mono m b hp hb hz r) 2
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2, pow_mul, pow_mul,
    Real.sq_sqrt m.hz, Real.sq_sqrt b.hz] at h
  exact h

private theorem odd_mass_term (h : ℕ) :
    m.z^h * (m.p + m.boundary) ≤ mass m (2*h+1) := by
  induction h with
  | zero => simp [mass]
  | succ h ih =>
    rw [show 2*(h+1)+1=2*h+1+2 by omega, mass.eq_3 m (2*h+1), pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih m.hz).trans
      (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans m.hp) (mass_pos m _).le))

private theorem even_mass_terms (h : ℕ) :
    m.z^h * (m.z + ((h:ℝ)+1)*(m.p+m.boundary)) ≤ mass m (2*h+2) := by
  have hp := m.hp
  have hz := m.hz
  have hb := m.hb
  induction h with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mass, zero_add]
    nlinarith only [mul_le_mul_of_nonneg_right hp (add_nonneg (zero_le_one.trans hp) hb)]
  | succ h ih =>
    have a := (odd_mass_term m (h+1)).trans
      (le_mul_of_one_le_left (mass_pos m _).le hp)
    rw [show 2*(h+1)+2=2*h+2+2 by omega, mass.eq_3 m (2*h+2), Nat.cast_succ]
    rw [show 2*(h+1)+1=2*h+2+1 by omega] at a
    rw [pow_succ] at a ⊢
    linarith only [a, mul_le_mul_of_nonneg_left ih hz]

/-- The negative even-index term with boundary one never lowers the
column below the scale (k+1)/(k+2), even without an activity cap. -/
theorem even_boundary_square (hb : m.boundary = 1) (r : ℕ) (hr : 1 ≤ r)
    (he : r % 2 = 0) :
    (r:ℝ)*(r+2) * (m.z^(r-1)*(m.p+1-m.z)) ≤ mass m r ^ 2 := by
  obtain ⟨h, rfl⟩ : ∃ h, r = 2*h+2 := ⟨r/2-1, by omega⟩
  have a := even_mass_terms m h
  rw [hb] at a
  have hz := m.hz
  have hp := m.hp
  apply le_trans _ (pow_le_pow_left₀ (by positivity) a 2)
  rw [show 2*h+2-1=2*h+1 by omega, pow_succ, mul_comm 2 h, pow_mul]
  push_cast
  linarith only [sq_nonneg (m.z^h * ((2*(h:ℝ)+3)*m.z - ((h:ℝ)+1)*(m.p+1)))]

end Patterns.Weighted
