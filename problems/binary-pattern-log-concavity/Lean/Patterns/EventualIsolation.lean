import Patterns.EventualDecision

/-! Isolation of the only column that can vanish at the log-concavity threshold.
There is no upper bound on the activity, either pattern exponent or the score. -/

noncomputable section
namespace Patterns.Weighted.Eventual
open Switch Low Family

private theorem strict_pair {Z : ℝ} (m : Model Z) (k : ℕ) (hk : 1 ≤ k)
    (hs : m.rowShift = 0) (hd : m.degreeShift = 1) (hb : m.boundary = 0)
    (ho : k%2 = 1) : column m 1 k < column m 1 (k+2) := by
  have ha (i : ℕ) :
      column m 1 i = scale 1 i + weightFactor m 1 i * det m i / mass m (i+m.rowShift)^2 := by
    unfold column gamma weightFactor
    ring
  have hz := m.hz
  have h : det m k ≤ 0 := by
    have he : Even (k-1) := Nat.even_iff.mpr (by omega)
    rw [det,hs,add_zero,he.neg_pow,hb,zero_mul,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [ha,ha,det_next_pair _ _ hk,show k+2+m.rowShift=k+m.rowShift+2 by omega]
  apply add_lt_add_of_lt_of_le
  · unfold scale
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  rcases h.eq_or_lt with h|h
  · simp [h]
  have hr := contracts_on_negative m (c:=1) zero_le_one (by simp [hd]) (by omega)
    (by simp [hb]) (Or.inl hb) k hk (Or.inr (Or.inr hb)) h
  apply (div_le_div_iff₀ (sq_pos_of_pos (mass_pos _ _)) (sq_pos_of_pos (mass_pos _ _))).mpr
  unfold contracts at hr
  nlinarith only [mul_le_mul_of_nonpos_right hr h.le]

theorem odd_next {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (ho : j%2=1) :
    oddGap j t < oddGap (j+2) t := by
  let v := shortest 1 le_rfl t ht
  have h := strict_pair v.model j (by omega) rfl rfl rfl ho
  have hd : v.correction false = 1 := by simp [v,shortest,correction,Family.model]
  rw [← hd,shortest_odd_limit 1 le_rfl t ht j ho,
    shortest_odd_limit 1 le_rfl t ht (j+2) (by omega)] at h
  simpa using h

variable {Z : ℝ} (w : Family Z) {P K j k : ℕ}

/-- With a nonnegative lower envelope, only the descending orientation
can have zero fixed-column limit. -/
theorem orientation_of_zero (hp : 1 ≤ P) (hu : 0 ≤ Z) (hl : P ≤ w.a+w.b)
    (hk : 1 ≤ K) (hi : K ≤ k) (hn : 0 ≤ envelope P hp Z hu K)
    (hc : column w.model (w.correction false) k = 0) :
    w.base = true ∧ w.start = true ∧ k%2 = 1 := by
  let m := w.model
  let r := k + m.rowShift
  have hr : K ≤ r := hi.trans (Nat.le_add_right _ _)
  have hd : m.degreeShift = 0 ∨ m.degreeShift = 1 ∧ m.boundary = 0 := by
    cases h : w.base <;> cases j : w.start <;> simp [m,Family.model,h,j]
  have hb : m.boundary = 0 ∨ m.boundary = 1 := by
    simp only [m,Family.model]; split <;> simp
  change column m m.degreeShift k = 0 at hc
  have ho : r%2=1 := by
    by_contra hn'
    have he : (k+m.rowShift)%2=0 := by unfold r at hn'; omega
    have h := (even_floor m k (hk.trans hi) he hb hd).trans_eq hc
    exact (by unfold scale; positivity : 0 < scale 1 k).not_ge h
  rcases hd with hd|⟨hd,_⟩
  · let a := shortest P hp Z hu
    have hn' : 0 ≤ column a.model (a.correction false) r :=
      hn.trans ((min_le_right _ _).trans
        (a.wide_le false K r hk hr (Or.inr (Or.inr rfl))))
    rw [shortest_column P hp Z hu r (hk.trans hr), (Nat.odd_iff.mpr ho).neg_pow,
      mul_neg,neg_div,← sub_eq_add_neg,mul_div_assoc] at hn'
    have h₁ := nonneg_of_mul_nonneg_right hn' (by unfold scale; positivity)
    have hh : a.model.p ≤ m.p := by
      simp only [a,shortest,m,Family.model,Nat.cast_zero,add_zero]
      exact_mod_cast hl
    have hloss := mass_loss_mono m a.model hh m.hb w.hz' r
    have h₂ : ((r:ℝ)+1)*(m.z^r / mass m r ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hloss (by positivity)).trans (sub_nonneg.mp h₁)
    have hz := m.hz
    have h₃ : (k:ℝ)*(m.z^r / mass m r ^ 2) < 1 := by
      have hkr : (k:ℝ) ≤ r := by exact_mod_cast Nat.le_add_right k m.rowShift
      rcases (show 0 ≤ m.z^r / mass m r ^ 2 by positivity).eq_or_lt with h|h
      · rw [← h,mul_zero]; norm_num
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) h) h₂
    have he : Even (r-1) := Nat.even_iff.mpr (by omega)
    have hg : -(m.z^r) ≤ det m k := by
      have hb' := m.hb
      have hp' := m.hp
      unfold det
      rw [show k+m.rowShift-1=r-1 by rfl,he.neg_pow]
      conv_lhs => rw [show r=r-1+1 by omega,pow_succ]
      rw [mul_sub]
      linarith only [show 0 ≤ m.z^(r-1)*(m.boundary*(m.p+m.boundary)) by positivity]
    have h₄ : 0 < gamma m k := by
      unfold gamma
      rw [hd,Nat.cast_zero,add_zero]
      refine lt_of_lt_of_le (sub_pos.mpr h₃) ?_
      rw [← mul_div_assoc,sub_eq_add_neg,← neg_div,← mul_neg]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg (by positivity)) (sq_nonneg _))
    exact False.elim ((mul_pos (by unfold scale; positivity : 0 < scale (m.degreeShift:ℝ) k)
      h₄).ne' hc)
  · have h : w.base = true ∧ w.start = true := by
      cases a : w.base <;> cases b : w.start <;> simp [m,Family.model,a,b] at hd ⊢
    exact ⟨h.1,h.2,by simpa [r,m,Family.model,h.1,h.2] using ho⟩

/-- Equality at the log-concavity threshold forces all four extremal choices. -/
theorem only_zero (hp : 1 ≤ P) (hu : 0 ≤ Z) (hl : P ≤ w.a+w.b)
    (hk : 1 ≤ K) (hi : K ≤ k) (hj : K ≤ j) (hu' : j ≤ K+1) (ho : j%2=1)
    (he : oddGap j (Z/(P:ℝ)^2) = 0)
    (hc : column w.model (w.correction false) k = 0) :
    w.base = true ∧ w.start = true ∧ k=j ∧ w.a+w.b=P ∧ w.z=Z := by
  have hP : 0 < (P:ℝ) := by exact_mod_cast hp
  have hn : 0 ≤ envelope P hp Z hu K := by
    rw [envelope_normalized P hp Z hu K j hk hj hu' ho, he]
    exact le_min (by unfold scale; positivity) le_rfl
  obtain ⟨a,b,c⟩ := orientation_of_zero w hp hu hl hk hi hn hc
  have kj : k=j := by
    by_contra ne
    have hb := w.envelope_le_column P hp Z hu hl w.hz' (j+1) k (by omega) (by omega)
    rw [hc,envelope_normalized P hp Z hu (j+1) (j+2) (by omega) (by omega)
      (by omega) (by omega)] at hb
    have ht : 0 < oddGap (j+2) (Z/(P:ℝ)^2) :=
      he.symm.trans_lt (odd_next (by positivity) ho)
    exact (lt_min (by unfold scale; positivity) ht).not_ge hb
  subst k
  refine ⟨a,b,rfl,?_⟩
  rw [down_limit w a b rfl ho] at hc
  have hpos : 0 < Z := by
    by_contra! h
    rw [le_antisymm h hu,zero_div,oddGap,loss,zero_pow (by omega : j≠0),
      zero_div,mul_zero,sub_zero,mul_one] at he
    exact (by unfold scale; positivity : 0 < scale 1 j).ne' he
  have hq : (P:ℝ) ≤ ((w.a+w.b:ℕ):ℝ) := by exact_mod_cast hl
  have hq' : 0 < ((w.a+w.b:ℕ):ℝ) := hP.trans_le hq
  have hz := w.hz
  have ht : ¬ w.z/((w.a+w.b:ℕ):ℝ)^2 < Z/(P:ℝ)^2 := by
    intro h
    exact (oddGap_strict (hk.trans hj) (by positivity) h).ne (he.trans hc.symm)
  have hp' : w.a+w.b=P := by
    by_contra h
    have hlt : (P:ℝ) < ((w.a+w.b:ℕ):ℝ) := by exact_mod_cast (show P < w.a+w.b by omega)
    apply ht
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right w.hz' (by positivity))
      (div_lt_div_of_pos_left hpos (by positivity) (by gcongr))
  rw [hp'] at ht
  exact ⟨hp',w.hz'.eq_or_lt.resolve_right fun h => ht (div_lt_div_of_pos_right h (by positivity))⟩

end Patterns.Weighted.Eventual
