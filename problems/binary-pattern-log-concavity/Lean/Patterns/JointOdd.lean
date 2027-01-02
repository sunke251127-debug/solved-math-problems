import Patterns.AxisFailure

/-!
# Strict comparisons at odd tiling indices

If the degree shift is zero, the multiplier alone leaves a strict
margin. For the descending pair the odd columns increase strictly
with the score, even at arbitrary positive activity.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Family Low

variable {Z : ℝ} (m : Model Z) {P K k : ℕ}

theorem scale_strict {i j : ℕ} (h : i < j) : scale 1 i < scale 1 j := by
  have h' : (i:ℝ) < j := by exact_mod_cast h
  unfold scale
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [h']

theorem odd_strict (hk : 1 ≤ k) (ho : (k+m.rowShift)%2 = 1) (hd : m.degreeShift = 0) :
    let r := k+m.rowShift
    scale 1 r * (1-((r:ℝ)+1)*(m.z^r/mass m r^2)) < column m m.degreeShift k := by
  intro r
  have he : Even (r-1) := Nat.even_iff.mpr (by dsimp [r]; omega)
  have hz := m.hz
  have hp := m.hp
  have hb := m.hb
  have hn : -(m.z^r) ≤ det m k := by
    unfold det
    rw [show k+m.rowShift-1=r-1 by rfl, he.neg_pow]
    conv_lhs => rw [show r=r-1+1 by dsimp [r]; omega, pow_succ]
    rw [mul_sub]
    exact neg_le_sub_iff_le_add.mpr (by linarith only
      [show 0 ≤ m.z^(r-1)*(m.boundary*(m.p+m.boundary)) by positivity])
  have h : 1-((k:ℝ)+m.degreeShift)*(m.z^r/mass m r^2) ≤ gamma m k := by
    unfold gamma
    rw [← mul_div_assoc, sub_eq_add_neg, ← neg_div, ← mul_neg]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by positivity)) (sq_nonneg _))
  unfold column
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h (by unfold scale; positivity))
  rw [hd,Nat.cast_zero,add_zero,show scale 0 k = 1 by
    simp [scale, div_self (by positivity : (k:ℝ)+1 ≠ 0)],one_mul]
  let a := m.z^r/mass m r^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hi : (k:ℝ) ≤ r := by exact_mod_cast Nat.le_add_right k m.rowShift
  apply lt_of_lt_of_le _ (sub_le_sub_left (mul_le_mul_of_nonneg_right hi ha) 1)
  change scale 1 r * (1-((r:ℝ)+1)*a) < 1-r*a
  unfold scale
  field_simp
  linarith only [ha]

variable (w : Family Z)

theorem other_strict (hP : 1 ≤ P) (hK : 1 ≤ K) (hl : P ≤ w.a+w.b) (hk : K ≤ k)
    (ho : (k+w.model.rowShift)%2=1) (hd : w.model.degreeShift = 0) :
    reference P K w.z < column w.model (w.correction false) k := by
  let r := k+w.model.rowShift
  let a := shortest P hP w.z w.hz
  have hr : K ≤ r := hk.trans (Nat.le_add_right _ _)
  rw [reference_eq hP hK w.hz]
  apply lt_of_le_of_lt (a.envelope_le_column P hP w.z w.hz le_rfl le_rfl K r hK hr)
  rw [shortest_column P hP w.z w.hz r (hK.trans hr), (Nat.odd_iff.mpr ho).neg_pow,
    mul_neg, neg_div, ← sub_eq_add_neg, mul_div_assoc]
  have hp : a.model.p ≤ w.model.p := by
    simp only [a,shortest,Family.model,Nat.cast_zero,add_zero]
    exact_mod_cast hl
  have h := mass_loss_mono w.model a.model hp w.model.hb le_rfl r
  apply lt_of_le_of_lt _ (odd_strict w.model (hK.trans hk) ho hd)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left h (by positivity)) 1) (by unfold scale; positivity)

private theorem decompose (k : ℕ) :
    column m 1 k = scale 1 k + weightFactor m 1 k * det m k / mass m (k+m.rowShift)^2 := by
  unfold column gamma weightFactor
  ring

theorem odd_step (hs : m.rowShift = 0) (hd : m.degreeShift = 1) (hb : m.boundary = 0)
    (hz : 0 < m.z) (ho : k%2 = 1) : column m 1 k < column m 1 (k+2) := by
  have hk : 1 ≤ k := by omega
  have h : det m k < 0 := by
    rw [det,hb,zero_mul,zero_sub,hs,add_zero,(show Even (k-1) from Nat.even_iff.mpr (by omega)).neg_pow]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos hz)
  have hr := contracts_on_negative m (c:=1) zero_le_one (by simp [hd])
    (by omega) (by simp [hb]) (.inl hb) k hk (.inr (.inr hb)) h
  rw [decompose,decompose,det_next_pair m k hk,show k+2+m.rowShift=k+m.rowShift+2 by omega]
  apply add_lt_add_of_lt_of_le (scale_strict (by omega))
  apply (div_le_div_iff₀ (sq_pos_of_pos (mass_pos _ _)) (sq_pos_of_pos (mass_pos _ _))).mpr
  unfold contracts at hr
  nlinarith only [mul_le_mul_of_nonpos_right hr h.le]

end Patterns.Weighted.Joint
