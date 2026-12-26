import Patterns.AxisWords

/-!
# An even tiling index cannot attain the reference at z ≥ 1

Keeping the factor p in the lower mass bound gives strictness for
p > 1. When p = 1, the only remaining square is nonzero at z ≥ 1.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis

variable {Z : ℝ} (m : Model Z)

private theorem odd_mass (h : ℕ) :
    m.z^h*(m.p+m.boundary) ≤ mass m (2*h+1) := by
  induction h with
  | zero => simp [mass]
  | succ h ih =>
    rw [show 2*(h+1)+1=2*h+1+2 by omega,mass.eq_3 m (2*h+1),pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih m.hz).trans
      (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans m.hp) (mass_pos m _).le))

theorem even_mass (h : ℕ) :
    m.z^h*(m.z+((h:ℝ)+1)*m.p*(m.p+m.boundary)) ≤ mass m (2*h+2) := by
  induction h with
  | zero => simp [mass,add_comm]
  | succ h ih =>
    have hh := mul_le_mul_of_nonneg_left (odd_mass m (h+1)) (zero_le_one.trans m.hp)
    rw [show 2*(h+1)+2=2*h+2+2 by omega,mass.eq_3 m (2*h+2),Nat.cast_succ]
    rw [show 2*(h+1)+1=2*h+2+1 by omega,pow_succ] at hh
    rw [pow_succ]
    linarith only [hh,mul_le_mul_of_nonneg_left ih m.hz]

theorem even_square (hb : m.boundary = 1) (hz : 1 ≤ m.z)
    (r : ℕ) (hr : 1 ≤ r) (he : r%2 = 0) :
    (r:ℝ)*(r+2)*(m.z^(r-1)*(m.p+1-m.z)) < mass m r ^ 2 := by
  obtain ⟨h,rfl⟩ : ∃ h, r = 2*h+2 := ⟨r/2-1,by omega⟩
  have h₀ := even_mass m h
  rw [hb] at h₀
  have hp := m.hp
  have hp' : 0 < m.p := zero_lt_one.trans_le hp
  have hz' : 0 < m.z := zero_lt_one.trans_le hz
  have hh : 0 < (h:ℝ)+1 := by positivity
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by positivity) h₀ 2)
  rw [show 2*h+2-1=2*h+1 by omega,pow_succ,mul_comm 2 h,pow_mul]
  push_cast
  rcases hp.eq_or_lt with hp|hp
  · rw [← hp]
    have hx : 0 < (2*(h:ℝ)+3)*m.z - ((h:ℝ)+1)*(1+1) := by
      nlinarith only [hz, mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg h : 0 ≤ (h:ℝ))]
    linarith only [sq_pos_of_pos (mul_pos (pow_pos hz' h) hx)]
  · apply lt_of_le_of_lt (b:= (m.z^h*(m.z+((h:ℝ)+1)*(m.p+1)))^2)
    · linarith only [sq_nonneg (m.z^h*((2*(h:ℝ)+3)*m.z-((h:ℝ)+1)*(m.p+1)))]
    · apply pow_lt_pow_left₀ _ (by positivity) (by decide)
      have h₁ := lt_mul_of_one_lt_right hh hp
      exact mul_lt_mul_of_pos_left
        (add_lt_add_right (mul_lt_mul_of_pos_right h₁ (by positivity)) _) (by positivity)

theorem even_strict (k : ℕ) (hk : 1 ≤ k) (hz : 1 ≤ m.z)
    (he : (k+m.rowShift)%2 = 0) (hb : m.boundary = 0 ∨ m.boundary = 1)
    (hd : m.degreeShift = 0 ∨ m.degreeShift = 1 ∧ m.boundary = 0) :
    scale 1 k < column m m.degreeShift k := by
  let r := k+m.rowShift
  have hr : 1 ≤ r := by dsimp [r]; omega
  have ho : Odd (r-1) := Nat.odd_iff.mpr (by dsimp [r]; omega)
  have hz' : 0 < m.z := zero_lt_one.trans_le hz
  have hs := mass_pos m r
  have eq : det m k = -(m.z^(r-1)*(m.boundary*(m.p+m.boundary)-m.z)) := by
    unfold det
    rw [show k+m.rowShift-1=r-1 by rfl,ho.neg_pow,neg_mul]
  rcases hd with hd|⟨hd,hb'⟩
  · have h : (r:ℝ)*(r+2)*(-det m k) < mass m r^2 := by
      rw [eq,neg_neg]
      rcases hb with hb|hb
      · rw [hb,zero_mul,zero_sub,mul_neg,mul_neg]
        exact (neg_nonpos.mpr (by positivity)).trans_lt (sq_pos_of_pos hs)
      · rw [hb,one_mul]
        exact even_square m hb hz r hr he
    have h' : (k:ℝ)*(k+2)*(-det m k) < mass m r^2 := by
      rcases le_total 0 (-det m k) with hn|hn
      · have hkr : (k:ℝ) ≤ r := by exact_mod_cast Nat.le_add_right k m.rowShift
        exact lt_of_le_of_lt (by gcongr) h
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans_lt (sq_pos_of_pos hs)
    unfold column gamma
    rw [hd,Nat.cast_zero,add_zero,show scale 0 k = 1 by
      simp [scale,div_self (by positivity : (k:ℝ)+1 ≠ 0)],one_mul]
    change scale 1 k < 1+(k:ℝ)*det m k/mass m r^2
    unfold scale
    field_simp
    linarith only [h']
  · have hn : 0 < det m k := by
      rw [eq,hb',zero_mul,zero_sub,mul_neg,neg_neg]
      positivity
    unfold column gamma
    rw [hd,Nat.cast_one]
    exact lt_mul_of_one_lt_right (by unfold scale; positivity)
      (lt_add_of_pos_right _ (by positivity))

end Patterns.Weighted.Joint
