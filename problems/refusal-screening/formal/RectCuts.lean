import RectSys
/-! Fixing labels not in the retained subsystem.  G is the free set,
S the deliberately chosen failures, Q the arbitrary first batch. -/
namespace Screening.Rect

variable {A B Y Z : Test} {L U V P Q R S G T : F} {x i h j t c d : ℕ}

def res (A : Test) (L G S : F) : Test :=
  fun P N => pay A (L \ G) S (P ∩ G) (N ∩ G)

theorem Law.residual (a : Law A) (L G S : F) : Law (res A L G S) := by
  have b := a.paid (L \ G) S
  constructor
  · intro P R X N u v
    exact b.mono (Finset.inter_subset_inter u (by rfl)) (Finset.inter_subset_inter v (by rfl))
  · intro P R x u v
    unfold res at *
    by_cases g : x ∈ G
    · have e (W : F) : insert x W ∩ G = insert x (W ∩ G) := by ext d; simp; grind
      rw [e] at u v
      exact b.drop _ _ _ u v
    · have e : insert x P ∩ G = P ∩ G := by ext d; simp; grind
      rwa [e] at u

def Cut (L : F) (A : Test) (Q : F) (c j t : ℕ) : Prop :=
  ∃ (G S : F), G ⊆ L ∧ Disjoint G Q ∧ S ⊆ L \ G ∧ S.card ≤ c ∧
    Hard j t G (res A L G S)

theorem Cut.reduce (a : Cut L A Q c i h) (le : c ≤ d) (pos : 1≤j) (row : j≤i) (col : t≤h) :
    Cut L A Q d j t := by
  obtain ⟨G,S,g,m,s,e,w⟩ := a
  exact ⟨G,S,g,m,s,le_trans e le,w.reduce pos row col⟩

theorem vac (a : Law A) (L Q : F) (i c : ℕ) : Cut L A Q c i 0 :=
  ⟨∅,∅,by simp,by simp,by simp,by simp,.zero (a.residual _ _ _)⟩

theorem skipY (ok : Law A) (s : Split x U V A Y Z)
    (a : Cut U Y (Q ∩ U) c j t) : Cut (insert x (U ∪ V)) A Q c j t := by
  obtain ⟨G,S,g,m,r,e,w⟩ := a
  have u := s.left
  have xf : x ∉ S := by grind
  refine ⟨G,S,?_,?_,?_,e,w.imp (ok.residual _ _ _) ?_⟩
  · grind
  · rw [Finset.disjoint_left] at m ⊢; grind
  · grind
  · intro P N z
    unfold res pay at z ⊢
    have n := (s.req _ _ z).1.resolve_left (by simp; grind)
    convert n using 1
    · ext d; simp; grind
    · ext d; simp; grind

theorem skipN (ok : Law A) (s : Split x U V A Y Z)
    (a : Cut V Z (Q ∩ V) c j t) : Cut (insert x (U ∪ V)) A Q (c+1) j t := by
  obtain ⟨G,S,g,m,r,e,w⟩ := a
  have u := s.right
  have xf : x ∉ S := by grind
  refine ⟨G,insert x S,?_,?_,?_,?_,w.imp (ok.residual _ _ _) ?_⟩
  · grind
  · rw [Finset.disjoint_left] at m ⊢; grind
  · grind
  · rw [Finset.card_insert_of_notMem xf]; omega
  · intro P N z
    unfold res pay at z ⊢
    have n := (s.req _ _ z).2.resolve_left (by simp; grind)
    convert n using 1
    · ext d; simp; grind
    · ext d; simp; grind

theorem baseCut (a : Law A) (small : ∀ P : F, A P ∅ → h ≤ P.card) (q : Q ⊆ L) :
    Cut L A Q 0 1 (h-Q.card) := by
  refine ⟨L \ Q,∅,Finset.sdiff_subset,?_,by simp,by simp,.one (a.residual _ _ _) ?_⟩
  · rw [Finset.disjoint_left]; grind
  · intro P w
    unfold res pay at w
    have eq : L \ (L \ Q) = Q := by ext y; simp; grind
    simp only [eq,Finset.sdiff_empty,Finset.empty_inter,Finset.union_empty] at w
    have b := small _ w
    have c := Finset.card_union_le Q (P ∩ (L \ Q))
    have d : (P ∩ (L \ Q)).card ≤ P.card := Finset.card_le_card Finset.inter_subset_left
    omega

end Screening.Rect
