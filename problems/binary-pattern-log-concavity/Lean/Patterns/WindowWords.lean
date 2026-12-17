import Patterns.WindowOpen
import Patterns.FirstBound
import Patterns.RunFamily

/-! The minimum over parameters is forced by actual words in at most two
columns. The strict half here covers the exact finite regions proved in
Lean for all four orientations. -/

noncomputable section
namespace Patterns.Weighted.Window.Box

variable (q : Box)

def region (w : Family) (n k : ℕ) : Prop :=
  w.a+w.b=1 ∨ k=1 ∨ w.longStart k ≤ n

theorem strict (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) (w : Family) (hw : q.accepts w)
    (n k : ℕ) (hn : 1 ≤ n) (hk : K ≤ k) (hi : 0 < w.words n k) (hr : region w n k) :
    q.best useDegree K < w.gap useDegree n k := by
  apply (q.open_le useDegree K hK w hw).trans_lt
  apply ((w.best_isLeast useDegree K hK).2
    (show column w.model (w.correction useDegree) k ∈ _ from ⟨k,hk,rfl⟩)).trans_lt
  by_cases hp : w.a+w.b=1
  · exact w.weighted_three_column_bound hp useDegree n k hn (by omega) hi
  rcases hr with h|h|h
  · contradiction
  · subst k
    exact w.first_bound useDegree n hn hi
  · exact w.long_column useDegree (by have := w.hp; omega) n k (by omega) h

/-- Every larger constant fails even at arbitrarily large lengths. One
fixed pattern split and one of K, K+1 suffice. -/
theorem witness (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    ∃ (w : Family) (k : ℕ), (w=q.near K ∨ w=q.far) ∧ q.contains w ∧
      (k=K ∨ k=K+1) ∧ ∀ x : ℝ, q.best useDegree K < x → ∀ N : ℕ,
      ∃ n, 1 ≤ n ∧ N ≤ n ∧ w.longStart k ≤ n ∧ 0 < w.words n k ∧ w.gap useDegree n k < x := by
  obtain ⟨w,hc,hw,he⟩ := q.attained useDegree K
  obtain ⟨k,hk,ht⟩ := w.best_tendsto useDegree K hK
  refine ⟨w,k,hc,hw,hk,?_⟩
  intro x hx N
  rw [he] at hx
  have hv : 0 < mass w.model (k+w.model.rowShift) /
      ((k+w.model.degreeShift).factorial : ℝ) := by
    apply div_pos (mass_pos _ _)
    exact_mod_cast Nat.factorial_pos _
  open Filter in
    obtain ⟨n,hn,hi,hg⟩ := ((eventually_ge_atTop (N+1+w.longStart k)).and
      (((w.words_leading k).eventually_const_lt hv).and (ht.eventually_lt_const hx))).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨n,by omega,by omega,by omega,(div_pos_iff_of_pos_right (pow_pos hn' _)).mp hi,hg⟩

theorem words_sInf (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), q.accepts w ∧ 1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧
      0 < w.words n k ∧ region w n k ∧ x = w.gap useDegree n k} = q.best useDegree K := by
  obtain ⟨w,k,_,hw,hk,h⟩ := q.witness useDegree K hK
  have hw' := q.accepts_of_contains _ hw
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,hn,hn',hr,hi,_⟩ := h _ (lt_add_one _) N
    exact ⟨_,w,n,k,hw',hn,hn',by omega,hi,Or.inr (Or.inr hr),rfl⟩
  · rintro x ⟨v,n,j,hv,hn,_,hj,hi,hr,rfl⟩
    exact (q.strict useDegree K hK v hv n j hn hj hi hr).le
  · intro x hx
    obtain ⟨n,hn,hn',hr,hi,hg⟩ := h x hx N
    exact ⟨_,⟨w,n,k,hw',hn,hn',by omega,hi,Or.inr (Or.inr hr),rfl⟩,hg⟩

end Patterns.Weighted.Window.Box
