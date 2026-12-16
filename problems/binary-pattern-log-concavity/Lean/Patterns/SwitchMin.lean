import Patterns.SwitchSeparation

/-! The entire set of minimizing column limits is contained in
the first two retained columns whenever the weight or correction is positive. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

private theorem det_ne (hz : 0 < w.z) (k : ℕ) : det w.model k ≠ 0 := by
  have hp := w.model.hp
  have h₁ : 0 < w.model.z := hz
  have hu := w.model.hz'
  rw [det]
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr h₁.ne'))
  have ht : w.model.boundary=0 ∨ w.model.boundary=1 := by
    simp only [model]
    split <;> simp
  rcases ht with h|h <;> rw [h] <;> linarith

private theorem positive_step (u : Bool) (hw : 0 < w.z ∨ 0 < w.correction u)
    (k : ℕ) (hk : 1 ≤ k) :
    w.best u k < column w.model (w.correction u) (k+2) := by
  apply Separation.step w.model _ _ k hk
  · exact hw.symm.imp_right (fun hz => ⟨hz,w.det_ne hz k⟩)
  · unfold correction; split <;> positivity
  · cases u <;> simp [correction,model]
    split <;> simp

theorem best_strict_two (u : Bool) (hw : 0 < w.z ∨ 0 < w.correction u)
    (k : ℕ) (hk : 1 ≤ k) : w.best u k < w.best u (k+2) := by
  have h : w.best u k ≤ w.best u (k+1) := by
    obtain ⟨j,hj,hj'⟩ := (w.best_isLeast u (k+1) (by omega)).1
    exact (w.best_isLeast u k hk).2 ⟨j,by omega,hj'⟩
  exact lt_min (w.positive_step u hw k hk)
    (h.trans_lt (w.positive_step u hw (k+1) (by omega)))

/-- The candidate test includes ties, so the two columns may alternate. -/
def minimizing (u : Bool) (K k : ℕ) : Prop :=
  (k=K ∨ k=K+1) ∧ column w.model (w.correction u) k = w.best u K

theorem minimizing_iff (u : Bool) (hw : 0 < w.z ∨ 0 < w.correction u)
    (K k : ℕ) (hK : 1 ≤ K) (hk : K ≤ k) :
    column w.model (w.correction u) k = w.best u K ↔ w.minimizing u K k := by
  refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  by_contra! he
  have hstrict := w.best_strict_two u hw K hK
  exact hstrict.not_ge ((w.best_isLeast u (K+2) (by omega)).2 ⟨k,by omega,h⟩)

theorem minimizing_cases (u : Bool) (K k : ℕ) :
    w.minimizing u K k ↔
    (k=K ∧ column w.model (w.correction u) K ≤ column w.model (w.correction u) (K+1)) ∨
    (k=K+1 ∧ column w.model (w.correction u) (K+1) ≤ column w.model (w.correction u) K) := by
  unfold minimizing best cutoff
  constructor
  · rintro ⟨rfl|rfl,h⟩
    · exact Or.inl ⟨rfl,h.le.trans (min_le_right _ _)⟩
    · exact Or.inr ⟨rfl,h.le.trans (min_le_left _ _)⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨Or.inl rfl,(min_eq_left h).symm⟩
    · exact ⟨Or.inr rfl,(min_eq_right h).symm⟩

end Patterns.Weighted.Family
