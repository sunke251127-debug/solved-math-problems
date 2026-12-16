import Patterns.WeightedFamily

/-! Parameter comparisons for the determinant term at a fixed score. -/

noncomputable section
namespace Patterns.Weighted.Window

variable (m t : Model)

def step (j : ℕ) := m.z * mass m j / mass m (j+2)

def plainSize (j : ℕ) := m.z^j / mass m j ^ 2

def edgeSize (j : ℕ) := m.z^(j-1)*(m.p+1-m.z) / mass m j ^ 2

theorem plain_nonneg (j : ℕ) : 0 ≤ plainSize m j := by
  have := m.hz
  unfold plainSize
  positivity

theorem edge_nonneg (j : ℕ) : 0 ≤ edgeSize m j := by
  have := m.hz
  have : 0 ≤ m.p+1-m.z := by linarith [m.hp,m.hz']
  unfold edgeSize
  positivity

theorem plain_step (j : ℕ) : plainSize m (j+2) = plainSize m j * step m j ^ 2 := by
  have h := mass_pos m j
  have h' := mass_pos m (j+2)
  unfold plainSize step
  rw [pow_add]
  field_simp

theorem edge_step (j : ℕ) (hj : 1 ≤ j) :
    edgeSize m (j+2) = edgeSize m j * step m j ^ 2 := by
  have h := mass_pos m j
  have h' := mass_pos m (j+2)
  unfold edgeSize step
  rw [show j+2-1=j-1+2 by omega,pow_add]
  field_simp

/-- The consecutive mass ratio increases with the weight, but its ratio
to the weight decreases. Both comparisons include weight zero. -/
theorem consecutive (hp : m.p=t.p) (he : m.boundary=t.boundary) (hz : m.z ≤ t.z)
    (j : ℕ) :
    mass t j * mass m (j+1) ≤ mass m j * mass t (j+1) ∧
    m.z * mass m j * mass t (j+1) ≤ t.z * mass t j * mass m (j+1) := by
  have hp0 : 0 ≤ t.p := zero_le_one.trans t.hp
  induction j with
  | zero =>
    simp only [mass,hp,he,one_mul,mul_one,le_refl,true_and]
    exact mul_le_mul_of_nonneg_right hz (add_nonneg hp0 t.hb)
  | succ j ih =>
    have hx := mul_nonneg m.hz t.hz
    have ha := mul_le_mul_of_nonneg_left ih.1 hx
    have hb := mul_le_mul_of_nonneg_right hz
      (mul_nonneg hp0 (mul_nonneg (mass_pos t (j+1)).le (mass_pos m (j+1)).le))
    change mass t (j+1) * mass m (j+2) ≤ mass m (j+1) * mass t (j+2) ∧
      m.z * mass m (j+1) * mass t (j+2) ≤ t.z * mass t (j+1) * mass m (j+2)
    rw [mass,mass,hp]
    constructor
    · linarith only [ih.2]
    · linarith only [ha,hb]

theorem step_mono (hp : m.p=t.p) (he : m.boundary=t.boundary) (hz : m.z ≤ t.z)
    (j : ℕ) : step m j ≤ step t j := by
  unfold step
  rw [div_le_div_iff₀ (mass_pos m _) (mass_pos t _), mass,mass,hp]
  have h := (consecutive m t hp he hz j).2
  linarith only [mul_le_mul_of_nonneg_left h (zero_le_one.trans t.hp)]

theorem step_sq (hp : m.p=t.p) (he : m.boundary=t.boundary) (hz : m.z ≤ t.z)
    (j : ℕ) : step m j ^ 2 ≤ step t j ^ 2 := by
  have hx : 0 ≤ step m j :=
    div_nonneg (mul_nonneg m.hz (mass_pos _ _).le) (mass_pos _ _).le
  exact pow_le_pow_left₀ hx (step_mono m t hp he hz j) _

end Patterns.Weighted.Window
