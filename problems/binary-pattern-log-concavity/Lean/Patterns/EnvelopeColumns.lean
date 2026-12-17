import Patterns.EnvelopeMass

/-! The infimum of all fixed-column limits, over the four orientations
and unbounded extra pattern lengths. No upper bound on the activity. -/

noncomputable section
namespace Patterns.Weighted.Family

/-- The type IV model with least permitted length and maximal activity. -/
def shortest (P : ℕ) (hP : 1 ≤ P) (u : ℝ) (hu : 0 ≤ u) : Family u :=
  ⟨true, true, P, 0, by omega, u, hu, le_rfl⟩

/-- The limiting scale, or the smaller of the two first limits at the shortest length. -/
def envelope (P : ℕ) (hP : 1 ≤ P) (u : ℝ) (hu : 0 ≤ u) (K : ℕ) : ℝ :=
  min (scale 1 K) ((shortest P hP u hu).best false K)

variable {Z : ℝ} (w : Family Z) (P : ℕ) (hP : 1 ≤ P) (u : ℝ) (hu : 0 ≤ u)
include hu hP

theorem shortest_column (k : ℕ) (hk : 1 ≤ k) :
    let a := shortest P hP u hu
    column a.model (a.correction false) k =
      scale 1 k * (1 + ((k:ℝ)+1)*(-u)^k/mass a.model k ^ 2) := by
  dsimp only
  let a := shortest P hP u hu
  have hd : det a.model k = (-u)^k := by
    change (-u)^(k+0-1) * (0 * (a.model.p + 0) - u) = _
    rw [zero_mul, zero_sub, ← pow_succ, show k+0-1+1=k by omega]
  unfold column gamma
  rw [show det (shortest P hP u hu).model k = _ from hd]
  change scale (↑(1:ℕ)) k * (1 + ((k:ℝ)+↑(1:ℕ))*(-u)^k/mass a.model (k+0)^2) = _
  simp [a]

/-- Only the scale at K and the first retained odd column need to be compared. -/
theorem envelope_eq (K j : ℕ) (hK : 1 ≤ K) (hj : K ≤ j) (hj' : j ≤ K+1)
    (ho : j % 2 = 1) :
    envelope P hP u hu K =
      min (scale 1 K) (scale 1 j *
        (1 - ((j:ℝ)+1)*u^j/mass (shortest P hP u hu).model j ^ 2)) := by
  let a := shortest P hP u hu
  have even (k : ℕ) (hk : K ≤ k) (he : k % 2 = 0) :
      scale 1 K ≤ column a.model (a.correction false) k := by
    rw [shortest_column P hP u hu k (hK.trans hk), (Nat.even_iff.mpr he).neg_pow]
    have h : scale 1 K ≤ scale 1 k := by
      have he' : (K:ℝ) ≤ k := by exact_mod_cast hk
      unfold scale
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    exact h.trans (le_mul_of_one_le_right (by unfold scale; positivity)
      (le_add_of_nonneg_right (by positivity)))
  have odd : column a.model (a.correction false) j =
      scale 1 j * (1 - ((j:ℝ)+1)*u^j/mass a.model j ^ 2) := by
    rw [shortest_column P hP u hu j (hK.trans hj), (Nat.odd_iff.mpr ho).neg_pow]
    simp only [a, mul_neg, neg_div, sub_eq_add_neg]
  change min (scale 1 K) (min (column a.model (a.correction false) K)
    (column a.model (a.correction false) (K+1))) = _
  rw [← odd]
  rcases hj.eq_or_lt with rfl|h
  · rw [min_left_comm, min_eq_left (even (K+1) (by omega) (by omega)), min_comm]
  · rw [show j = K+1 by omega, ← min_assoc, min_eq_left (even K le_rfl (by omega))]

omit hu hP in
private theorem scale_below (K k : ℕ) (hk : K ≤ k) : scale 1 K ≤ scale 1 k := by
  have hc : (K:ℝ) ≤ k := by exact_mod_cast hk
  unfold scale
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

omit hu hP in
/-- The even row stays above the scale term for every admissible boundary. -/
theorem even_floor (m : Model Z) (k : ℕ) (hk : 1 ≤ k)
    (he : (k+m.rowShift) % 2 = 0) (hb : m.boundary = 0 ∨ m.boundary = 1)
    (hd : m.degreeShift = 0 ∨ m.degreeShift = 1 ∧ m.boundary = 0) :
    scale 1 k ≤ column m m.degreeShift k := by
  let r := k+m.rowShift
  have hr : 1 ≤ r := by dsimp [r]; omega
  have ho : Odd (r-1) := Nat.odd_iff.mpr (by dsimp [r]; omega)
  have h0 := m.hz
  have hs := mass_pos m r
  have eq : det m k = -(m.z^(r-1)*(m.boundary*(m.p+m.boundary)-m.z)) := by
    unfold det
    rw [show k+m.rowShift-1=r-1 by rfl, ho.neg_pow, neg_mul]
  rcases hd with hd | ⟨hd,hb'⟩
  · have h : (r:ℝ)*(r+2)*(-det m k) ≤ mass m r ^ 2 := by
      rw [eq, neg_neg]
      rcases hb with hb|hb
      · rw [hb, zero_mul, zero_sub, mul_neg, mul_neg]
        exact (neg_nonpos.mpr (by positivity)).trans (sq_nonneg _)
      · rw [hb, one_mul]
        exact even_boundary_square m hb r hr he
    have h' : (k:ℝ)*(k+2)*(-det m k) ≤ mass m r ^ 2 := by
      rcases le_total 0 (-det m k) with hn|hn
      · have hkr : (k:ℝ) ≤ r := by exact_mod_cast Nat.le_add_right k m.rowShift
        exact le_trans (by gcongr) h
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (sq_nonneg _)
    unfold column gamma
    rw [hd, Nat.cast_zero, add_zero, show scale 0 k = 1 by
      simp [scale, div_self (by positivity : (k:ℝ)+1 ≠ 0)], one_mul]
    change scale 1 k ≤ 1 + (k:ℝ)*det m k / mass m r ^ 2
    unfold scale
    field_simp
    linarith only [h']
  · have hn : 0 ≤ det m k := by
      rw [eq,hb',zero_mul,zero_sub,mul_neg,neg_neg]
      positivity
    unfold column gamma
    rw [hd,Nat.cast_one]
    exact le_mul_of_one_le_right (by unfold scale; positivity)
      (le_add_of_nonneg_right (by positivity))

omit hu hP in
private theorem odd_shift (a : ℝ) (ha : 0 ≤ a) (k r : ℕ) (hk : k ≤ r) :
    scale 1 r * (1-((r:ℝ)+1)*a) ≤ 1-(k:ℝ)*a := by
  have h : (k:ℝ) ≤ r := by exact_mod_cast hk
  apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_right h ha) 1)
  unfold scale
  field_simp
  linarith only [ha]

omit hu hP in
private theorem odd_floor (m : Model Z) (k : ℕ) (hk : 1 ≤ k)
    (ho : (k+m.rowShift) % 2 = 1)
    (hd : m.degreeShift = 0 ∨ m.degreeShift = 1 ∧ m.rowShift = 0) :
    let r := k+m.rowShift
    scale 1 r * (1-((r:ℝ)+1)*(m.z^r / mass m r ^ 2)) ≤ column m m.degreeShift k := by
  intro r
  have he : Even (r-1) := Nat.even_iff.mpr (by dsimp [r]; omega)
  have hz := m.hz
  have hpos := mass_pos m r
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
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by unfold scale; positivity))
  rcases hd with hd|⟨hd,hs⟩
  · rw [hd,Nat.cast_zero,add_zero,show scale 0 k = 1 by
      simp [scale, div_self (by positivity : (k:ℝ)+1 ≠ 0)], one_mul]
    exact odd_shift _ (by positivity) k r (Nat.le_add_right _ _)
  · rw [hd,Nat.cast_one, show r=k by simp [r,hs]]

/-- All fixed-column limits, even for activities greater than one. -/
theorem envelope_le_column (hl : P ≤ w.a+w.b) (hz : w.z ≤ u)
    (K k : ℕ) (hK : 1 ≤ K) (hk : K ≤ k) :
    envelope P hP u hu K ≤ column w.model (w.correction false) k := by
  let a := shortest P hP u hu
  let r := k+w.model.rowShift
  have hr : K ≤ r := hk.trans (Nat.le_add_right _ _)
  have hd : w.model.degreeShift = 0 ∨
      w.model.degreeShift = 1 ∧ w.model.rowShift = 0 ∧ w.model.boundary = 0 := by
    cases h : w.base <;> cases j : w.start <;> simp [model,h,j]
  have hb : w.model.boundary = 0 ∨ w.model.boundary = 1 := by
    simp only [model]; split <;> simp
  change envelope P hP u hu K ≤ column w.model w.model.degreeShift k
  rcases (show r % 2 = 0 ∨ r % 2 = 1 by omega) with he|ho
  · exact (min_le_left _ _).trans ((scale_below K k hk).trans
      (even_floor w.model k (hK.trans hk) he hb (hd.imp_right fun h => ⟨h.1,h.2.2⟩)))
  apply (min_le_right _ _).trans
  apply (a.wide_le false K r hK hr (Or.inr (Or.inr rfl))).trans
  rw [shortest_column P hP u hu r (hK.trans hr), (Nat.odd_iff.mpr ho).neg_pow,
      mul_neg, neg_div, ← sub_eq_add_neg, mul_div_assoc]
  have hp : a.model.p ≤ w.model.p := by
    simp only [a,shortest,model,Nat.cast_zero,add_zero]
    exact_mod_cast hl
  have h := mass_loss_mono w.model a.model hp w.model.hb hz r
  apply le_trans _ (odd_floor w.model k (hK.trans hk) ho
    (hd.imp_right fun v => ⟨v.1,v.2.1⟩))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left h (by positivity)) 1) (by unfold scale; positivity)

end Patterns.Weighted.Family
