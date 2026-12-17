import Patterns.EnvelopeColumns

/-! Exact parity test for the two candidates. Under the unit activity
cap the only even exceptions have P = 1 and K in {2, 4, 6}. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (P : ℕ) (hP : 1 ≤ P) (u : ℝ) (hu : 0 ≤ u)
include hP hu

theorem envelope_odd (K : ℕ) (hK : 1 ≤ K) (ho : K % 2 = 1) :
    envelope P hP u hu K = scale 1 K *
      (1-((K:ℝ)+1)*u^K/mass (shortest P hP u hu).model K ^ 2) := by
  rw [envelope_eq P hP u hu K K hK le_rfl (by omega) ho]
  exact min_eq_right (mul_le_of_le_one_right (by unfold scale; positivity)
    (sub_le_self _ (by positivity)))

theorem envelope_even_iff (K : ℕ) (hK : 1 ≤ K) (he : K % 2 = 0) :
    envelope P hP u hu K = scale 1 K ↔
      ((K:ℝ)+2)^3*u^(K+1) ≤ mass (shortest P hP u hu).model (K+1)^2 := by
  rw [envelope_eq P hP u hu K (K+1) hK (by omega) le_rfl (by omega), min_eq_left_iff]
  have hm := mass_pos (shortest P hP u hu).model (K+1)
  unfold scale
  push_cast
  field_simp
  constructor <;> intro h <;> linarith only [h]

omit hP hu in
private theorem cube_step {Z : ℝ} (m : Model Z) (hz : m.z ≤ 1) (j : ℕ) (hj : 3 ≤ j)
    (hc : ((j:ℝ)+1)^3*m.z^j ≤ mass m j ^ 2) :
    (((j+2:ℕ):ℝ)+1)^3*m.z^(j+2) ≤ mass m (j+2) ^ 2 := by
  have hm := mass_pos m j
  have h0 := m.hz
  have h1 := mul_le_of_le_one_left hm.le hz
  have h2 := (mass_step m j).trans (le_mul_of_one_le_left (mass_pos m (j+1)).le m.hp)
  have h : 2*m.z*mass m j ≤ mass m (j+2) := by
    rw [mass.eq_3 m j]
    linarith only [h1,h2]
  have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hr : (((j+2:ℕ):ℝ)+1)^3 ≤ 4*((j:ℝ)+1)^3 := by
    push_cast
    have ha : (↑j+2+1:ℝ) ≤ 3/2*(j+1) := by linarith
    apply (pow_le_pow_left₀ (by positivity) ha 3).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [pow_add]
  calc
    _ ≤ 4*((j:ℝ)+1)^3*(m.z^j*m.z^2) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = (2*m.z)^2 * (((j:ℝ)+1)^3*m.z^j) := by ring
    _ ≤ (2*m.z)^2 * mass m j ^ 2 := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ ≤ mass m (j+2)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h 2

omit hP hu in
private theorem cube_tail {Z : ℝ} (m : Model Z) (hz : m.z ≤ 1) (j : ℕ) (hj : 3 ≤ j)
    (hc : ((j:ℝ)+1)^3*m.z^j ≤ mass m j ^ 2) (i : ℕ) :
    (((j+2*i:ℕ):ℝ)+1)^3*m.z^(j+2*i) ≤ mass m (j+2*i) ^ 2 := by
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    rw [show j+2*(i+1)=j+2*i+2 by omega]
    exact cube_step m hz _ (by omega) ih

private theorem cube_initial (hu' : u ≤ 1) (j : ℕ)
    (h : (j = 3 ∧ 2 ≤ P) ∨ j = 9) :
    let m := (shortest P hP u hu).model
    ((j:ℝ)+1)^3*m.z^j ≤ mass m j ^ 2 := by
  intro m
  have compare (b : Model 1) (hp : b.p ≤ m.p) (hb : b.boundary = 0) (hz : b.z = 1)
      (hc : ((j:ℝ)+1)^3 * b.z^j ≤ mass b j ^ 2) :
      ((j:ℝ)+1)^3*m.z^j ≤ mass m j ^ 2 := by
    have hm := mass_pos m j
    have ht := mass_pos b j
    have hh := mass_loss_mono m b hp (hb.le.trans m.hb) (hu'.trans hz.ge) j
    rw [← div_le_one (sq_pos_of_pos hm),mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
      (by rw [← mul_div_assoc]; exact (div_le_one (sq_pos_of_pos ht)).mpr hc)
  rcases h with ⟨rfl,hp⟩ | rfl
  · apply compare (shortest 2 (by decide) 1 zero_le_one).model _ rfl rfl
    · norm_num [shortest,model,mass]
    · simp [m,shortest,model]
      exact_mod_cast hp
  · apply compare (shortest 1 le_rfl 1 zero_le_one).model _ rfl rfl
    · norm_num [shortest,model,mass]
    · simp [m,shortest,model]
      exact_mod_cast hP

theorem envelope_even (hu' : u ≤ 1) (K : ℕ) (hK : 1 ≤ K) (he : K % 2 = 0)
    (h : 2 ≤ P ∨ 8 ≤ K) :
    envelope P hP u hu K = scale 1 K := by
  apply (envelope_even_iff P hP u hu K hK he).mpr
  let m := (shortest P hP u hu).model
  have applyFrom (j i : ℕ) (hj : (j = 3 ∧ 2 ≤ P) ∨ j = 9) (hi : K+1=j+2*i) :
      ((K:ℝ)+2)^3*u^(K+1) ≤ mass m (K+1)^2 := by
    have hc := cube_tail m hu' j (by omega) (cube_initial P hP u hu hu' j hj) i
    rw [← hi, Nat.cast_add, Nat.cast_one, show (K:ℝ)+1+1=K+2 by ring] at hc
    exact hc
  rcases h with h|h
  · exact applyFrom 3 (K/2-1) (Or.inl ⟨rfl,h⟩) (by omega)
  · exact applyFrom 9 (K/2-4) (Or.inr rfl) (by omega)

end Patterns.Weighted.Family
