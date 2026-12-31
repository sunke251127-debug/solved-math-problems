import RectCuts
import RectFixed
namespace Screening.Rect

variable {A Y Z : Test} {L U V P Q R S G T : F} {x i h j t c d : ℕ}

theorem joinRes (s : Split x U V A Y Z)
    (g : G ⊆ U) (t : T ⊆ V) (r : R ⊆ U \ G) (a : S ⊆ V \ T) :
    Split x G T (res A (insert x (U ∪ V)) (insert x (G ∪ T)) (R ∪ S))
      (res Y U G R) (res Z V T S) := by
  have u := s.left
  have v := s.right
  have sep := Finset.disjoint_left.mp s.sep
  refine ⟨by grind,by grind,Disjoint.mono g t s.sep,?_⟩
  intro P N w
  unfold res pay at *
  obtain ⟨y,z⟩ := s.req _ _ w
  constructor
  · by_cases xn : x ∈ N
    · exact Or.inl xn
    right
    have l := y.resolve_left (by simp; grind)
    convert l using 1
    · ext b; simp; grind
    · ext b; simp; grind
  · by_cases xp : x ∈ P
    · exact Or.inl xp
    right
    have n := z.resolve_left (by simp; grind)
    convert n using 1
    · ext b; simp; grind
    · ext b; simp; grind

theorem keep (ok : Law A) (s : Split x U V A Y Z) (xm : x ∉ Q)
    (y : Cut U Y (Q ∩ U) 0 (j+2) t) (n : Cut V Z (Q ∩ V) c (j+1) (t+1)) :
    Cut (insert x (U ∪ V)) A Q c (j+2) (t+1) := by
  obtain ⟨G,R,g,m,r,e,w⟩ := y
  obtain ⟨T,S,b,k,a,f,z⟩ := n
  have u := s.left
  have v := s.right
  have sep := Finset.disjoint_left.mp s.sep
  refine ⟨insert x (G ∪ T),R ∪ S,?_,?_,?_,?_,
    .node (ok.residual _ _ _) (joinRes s g b r a) w z⟩
  · grind
  · rw [Finset.disjoint_left] at m k ⊢; grind
  · grind
  · have := Finset.card_union_le R S; omega

theorem keepOne (ok : Law A) (s : Split x U V A Y Z) (xm : x ∉ Q)
    (y : Cut U Y (Q ∩ U) 0 1 t) (n : Hard (i+1) (h+1) V Z)
    (bound : (Q ∩ V).card ≤ size (i+1) (h+1)) :
    Cut (insert x (U ∪ V)) A Q (i+1) 1 (t+1) := by
  obtain ⟨G,R,g,m,r,e,w⟩ := y
  have fail : ¬Fixed Z (Q ∩ V) (i+2) := fun f => by
    have := stronger n (by omega) (fun _ h r => single n h r) Finset.inter_subset_right f
    omega
  unfold Fixed at fail
  push Not at fail
  obtain ⟨S,a,f,z⟩ := fail
  let T := V \ (Q ∩ V)
  have b : T ⊆ V := Finset.sdiff_subset
  have p : V \ T = Q ∩ V := by unfold T; ext d; simp; grind
  have ca : S ⊆ V \ T := by rw [p]; assumption
  have u := s.left
  have v := s.right
  have sep := Finset.disjoint_left.mp s.sep
  refine ⟨insert x (G ∪ T),R ∪ S,?_,?_,?_,?_,.one (ok.residual _ _ _) ?_⟩
  · grind
  · unfold T; rw [Finset.disjoint_left] at m ⊢; grind
  · unfold T; grind
  · have := Finset.card_union_le R S; omega
  · have low : ∀ X : F, res Z V T S X ∅ → 1 ≤ X.card := by
      intro X h
      by_contra l
      have ex : X = ∅ := Finset.card_eq_zero.mp (by omega)
      simp only [res,pay,ex,Finset.empty_inter,Finset.union_empty,p] at h
      exact z h
    exact (joinRes s g b r ca).minYes w.minYes low

end Screening.Rect
