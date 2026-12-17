import Patterns.WindowFormula

/-! Minimizing the fixed-parameter cutoff over both free parameters. -/

noncomputable section
namespace Patterns.Weighted.Window.Box

variable (q : Box) (w : Family)

theorem edge_best (hw : q.contains w) (heq : q.base≠q.start)
    (useDegree : Bool) (K k : ℕ) (hK : 1 ≤ K) (hk : k=K ∨ k=K+1)
    (hev : (k+q.shift)%2=0) :
    w.best useDegree K = 1-(k:ℝ)*edgeSize w.model (k+q.shift) := by
  unfold Family.best cutoff
  rw [q.edge_formula w hw heq _ _ hK,q.edge_formula w hw heq _ _ (by omega)]
  have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (edge_nonneg w.model (K+q.shift))
  have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) (K+1)) (edge_nonneg w.model (K+1+q.shift))
  rcases hk with rfl | rfl
  · rw [if_pos hev,if_neg (by omega : ¬(k+1+q.shift)%2=0),min_eq_left]
    · ring
    · linarith only [ha,hb]
  · rw [if_neg (by omega : ¬(K+q.shift)%2=0),if_pos hev,min_eq_right]
    · ring
    · linarith only [ha,hb]

theorem edge_choice (hw : q.contains w) (heq : q.base≠q.start)
    (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    (q.near K).best useDegree K ≤ w.best useDegree K := by
  obtain ⟨k,hk,hev⟩ : ∃ k, (k=K ∨ k=K+1) ∧ (k+q.shift)%2=0 := by
    by_cases h : (K+q.shift)%2=0
    · exact ⟨K,Or.inl rfl,h⟩
    · exact ⟨K+1,Or.inr rfl,by omega⟩
  rw [q.edge_best _ (q.near_mem K) heq _ _ k hK hk hev, q.edge_best _ hw heq _ _ k hK hk hev]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (q.edge_max w hw heq _ _ hK (by omega) (by omega) hev) (by positivity)) _

theorem plain_choices (hw : q.contains w) (heq : q.base=q.start)
    (useDegree : Bool) (K k : ℕ) (hk : 1 ≤ k) :
    (if k%2=0 then column q.far.model (q.far.correction useDegree) k
      else column (q.near K).model ((q.near K).correction useDegree) k)
      ≤ column w.model (w.correction useDegree) k := by
  rw [q.plain_formula _ q.far_mem heq _ _ hk, q.plain_formula _ (q.near_mem K) heq _ _ hk,
    q.plain_formula _ hw heq _ _ hk]
  by_cases h : k%2=0
  · simp only [if_pos h,one_mul]
    gcongr
    · exact (q.factor_pos _ _).le
    · exact q.plain_min w hw k
  · simp only [if_neg h,neg_one_mul]
    gcongr
    · exact (q.factor_pos _ _).le
    · exact q.plain_max w hw heq K k

theorem plain_both (hw : q.contains w) (heq : q.base=q.start)
    (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    min ((q.near K).best useDegree K) (q.far.best useDegree K) ≤ w.best useDegree K := by
  have h (k : ℕ) (hk : K ≤ k) :
      min ((q.near K).best useDegree K) (q.far.best useDegree K) ≤
        column w.model (w.correction useDegree) k := by
    apply le_trans _ (q.plain_choices w hw heq useDegree K k (by omega))
    split
    · exact (min_le_right _ _).trans ((q.far.best_isLeast useDegree K hK).2 ⟨k,hk,rfl⟩)
    · exact (min_le_left _ _).trans (((q.near K).best_isLeast useDegree K hK).2 ⟨k,hk,rfl⟩)
  exact le_min (h K le_rfl) (h (K+1) (by omega))

end Patterns.Weighted.Window.Box
