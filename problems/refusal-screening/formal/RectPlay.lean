import RectCuts
/-! Play p b i L A is a winning p-batch decision tree for the predicate A
with budget b, available labels L and strictly fewer than i further failures.
Every branch is consistent with a fixed failure set because the purchases
are removed from the available set. -/
namespace Screening.Rect

def Play : ℕ → ℕ → ℕ → F → Test → Prop
  | 0,_,_,_,A => A ∅ ∅
  | p+1,b,i,L,A => ∃ Q ⊆ L, ∃ q, Q.card + q ≤ b ∧ ∀ R ⊆ Q, R.card < i →
      Play p q (i-R.card) (L \ Q) (pay A Q R)

variable {p b i j h t q c : ℕ} {L G Q R S : F} {A B : Test}

theorem costs (s : S ⊆ L \ G) (Q : F) (e : j+S.card≤i)
    (r : R ⊆ Q ∩ G) (f : R.card < j) :
    (R ∪ (S ∩ Q)).card < i ∧
      j - R.card + (S \ Q).card ≤ i - (R ∪ (S ∩ Q)).card := by
  have d : Disjoint R (S ∩ Q) := by rw [Finset.disjoint_left]; grind
  have u : (S \ Q).card + (S ∩ Q).card = S.card := by
    rw [← Finset.card_union_of_disjoint (show Disjoint (S \ Q) (S ∩ Q) by
      rw [Finset.disjoint_left]; grind),Finset.sdiff_union_inter]
  rw [Finset.card_union_of_disjoint d]; omega

theorem project (w : Play p b i L A) (g : G ⊆ L) (s : S ⊆ L \ G)
    (e : j+S.card ≤ i)
    (m : ∀ P N : F, P ⊆ L → N ⊆ L → Disjoint S P → N ⊆ S ∪ G →
      A P N → B (P ∩ G) (N ∩ G)) : Play p b j G B := by
  induction p generalizing i j L G b S A B with
  | zero =>
    simpa [Play] using m ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simpa [Play] using w)
  | succ p ih =>
    obtain ⟨Q,u,q,d,run⟩ := w
    have v : (Q ∩ G).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_left
    refine ⟨Q ∩ G,Finset.inter_subset_right,q,by omega,?_⟩
    intro R r f
    obtain ⟨x,y⟩ := costs s Q e r f
    refine ih (run (R ∪ (S ∩ Q)) (by grind) x) (by grind) (by grind) y ?_
    intro P N pl nl pd nd z
    rw [Finset.disjoint_left] at pd
    unfold pay at z ⊢
    have a := m _ _ (by grind) (by grind) (by rw [Finset.disjoint_left]; grind) (by grind) z
    convert a using 1
    · ext x; simp; grind
    · ext x; simp; grind

theorem afterFirst (ok : Law A) (u : Q ⊆ L)
    (run : ∀ R ⊆ Q, R.card < i → Play p q (i-R.card) (L \ Q) (pay A Q R))
    (copy : Cut L A Q c j t) (pos : 1≤j) (bd : j+c≤i) :
    ∃ G B, Hard j t G B ∧ Play p q j G B := by
  obtain ⟨G,S,g,d,r,e,w⟩ := copy
  rw [Finset.disjoint_left] at d
  have parts : (S \ Q).card + (S ∩ Q).card = S.card := by
    rw [← Finset.card_union_of_disjoint (show Disjoint (S \ Q) (S ∩ Q) by
      rw [Finset.disjoint_left]; grind),Finset.sdiff_union_inter]
  refine ⟨G,_,w,project (S:=S \ Q)
    (run (S ∩ Q) Finset.inter_subset_right (by omega)) (by grind) (by grind) (by omega) ?_⟩
  intro P N pl nl pd nd z
  unfold res pay at *
  rw [Finset.disjoint_left] at pd
  exact ok.mono (by grind) (by grind) z

end Screening.Rect
