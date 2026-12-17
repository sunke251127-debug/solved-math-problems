import Patterns.WindowChoice

/-! The sharp envelope uses a single test, except for type IV with the
original scale and an even cutoff. In that case two tests suffice. -/

noncomputable section
namespace Patterns.Weighted.Window.Box

variable (q : Box)

def two (useDegree : Bool) (K : ℕ) : Prop :=
  q.base=true ∧ q.start=true ∧ useDegree=false ∧ K%2=0

instance (useDegree : Bool) (K : ℕ) : Decidable (q.two useDegree K) := by
  unfold two
  infer_instance

def best (useDegree : Bool) (K : ℕ) :=
  let x := (q.near K).best useDegree K
  if q.two useDegree K then min x (q.far.best useDegree K) else x

private theorem next_le (heq : q.base=q.start)
    (useDegree : Bool) (K : ℕ) (h : ¬q.two useDegree K) (hev : K%2=0) :
    q.factor useDegree (K+1) ≤ q.factor useDegree K := by
  have ht : (if useDegree then (0:ℝ) else q.degree) = 0 := by
    by_cases hd : useDegree=true
    · simp [hd]
    · have hb : q.base=false := by
        by_contra! hh
        exact h ⟨by simpa using hh,by simpa [← heq] using hh,by simpa using hd,hev⟩
      simp [degree,hb]
  unfold factor scale
  rw [ht]
  simp [div_self (by positivity : (K:ℝ)+1≠0),div_self (by positivity : (K:ℝ)+1+1≠0)]

private theorem upper (w : Family) (hw : q.contains w) (heq : q.base=q.start)
    (useDegree : Bool) (k : ℕ) (hk : 1 ≤ k) (hodd : ¬k%2=0) :
    column w.model (w.correction useDegree) k ≤ q.factor useDegree k := by
  rw [q.plain_formula _ hw heq _ _ hk,if_neg hodd,neg_one_mul]
  exact mul_le_of_le_one_right (q.factor_pos _ _).le (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (plain_nonneg _ _))))

private theorem lower (w : Family) (hw : q.contains w) (heq : q.base=q.start)
    (useDegree : Bool) (k : ℕ) (hk : 1 ≤ k) (hev : k%2=0) :
    q.factor useDegree k ≤ column w.model (w.correction useDegree) k := by
  rw [q.plain_formula _ hw heq _ _ hk,if_pos hev,one_mul]
  exact le_mul_of_one_le_right (q.factor_pos _ _).le
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (plain_nonneg _ _)))

theorem plain_single (w : Family) (hw : q.contains w) (heq : q.base=q.start)
    (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) (h : ¬q.two useDegree K) :
    (q.near K).best useDegree K ≤ w.best useDegree K := by
  let v := q.near K
  have hv := q.near_mem K
  have hh (k : ℕ) (hk : K ≤ k) :
      v.best useDegree K ≤ column v.model (v.correction useDegree) k :=
    (v.best_isLeast useDegree K hK).2 ⟨k,hk,rfl⟩
  have h₁ := q.plain_choices w hw heq useDegree K K hK
  have h₂ := q.plain_choices w hw heq useDegree K (K+1) (by omega)
  by_cases hev : K%2=0
  · have hodd : ¬(K+1)%2=0 := by omega
    rw [if_neg hodd] at h₂
    apply le_min _ ((hh (K+1) (by omega)).trans h₂)
    exact (hh (K+1) (by omega)).trans ((q.upper v hv heq _ _ (by omega) hodd).trans
      ((q.next_le heq _ _ h hev).trans (q.lower w hw heq _ _ hK hev)))
  · rw [if_neg hev] at h₁
    apply le_min ((hh K le_rfl).trans h₁)
    exact (hh K le_rfl).trans ((q.upper v hv heq _ _ hK hev).trans
      ((q.factor_next _ _).trans (q.lower w hw heq _ _ (by omega) (by omega))))

theorem le_best (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K)
    (w : Family) (hw : q.contains w) : q.best useDegree K ≤ w.best useDegree K := by
  unfold best
  dsimp only
  split
  · rename_i h
    exact q.plain_both w hw (h.1.trans h.2.1.symm) useDegree K hK
  · rename_i h
    by_cases heq : q.base=q.start
    · exact q.plain_single w hw heq useDegree K hK h
    · exact q.edge_choice w hw heq useDegree K hK

theorem attained (useDegree : Bool) (K : ℕ) :
    ∃ w : Family, (w=q.near K ∨ w=q.far) ∧ q.contains w ∧
      q.best useDegree K = w.best useDegree K := by
  unfold best
  dsimp only
  split
  · rcases le_total ((q.near K).best useDegree K) (q.far.best useDegree K) with h|h
    · exact ⟨_,Or.inl rfl,q.near_mem K,min_eq_left h⟩
    · exact ⟨_,Or.inr rfl,q.far_mem,min_eq_right h⟩
  · exact ⟨_,Or.inl rfl,q.near_mem K,rfl⟩

theorem isLeast (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    IsLeast {x : ℝ | ∃ (w : Family) (k : ℕ), q.contains w ∧ K ≤ k ∧
      x = column w.model (w.correction useDegree) k} (q.best useDegree K) := by
  constructor
  · obtain ⟨w,_,hw,he⟩ := q.attained useDegree K
    obtain ⟨k,hk,h⟩ := (w.best_isLeast useDegree K hK).1
    exact ⟨w,k,hw,hk,he.trans h.symm⟩
  · rintro x ⟨w,k,hw,hk,rfl⟩
    exact (q.le_best useDegree K hK w hw).trans ((w.best_isLeast useDegree K hK).2 ⟨k,hk,rfl⟩)

end Patterns.Weighted.Window.Box
