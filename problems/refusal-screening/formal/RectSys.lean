import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.SDiff

/-! Binary covering tests. A P R says that the positives P and negatives R
already purchased meet every demand. Disjoint support is used in Law.drop. -/
namespace Screening.Rect
abbrev F := Finset ℕ
abbrev Test := F → F → Prop
structure Law (A : Test) : Prop where
  mono : ∀ {P R X Y : F}, P ⊆ X → R ⊆ Y → A P R → A X Y
  drop : ∀ (P R : F) (x : ℕ), A (insert x P) R → A P (insert x R) → A P R

def pay (A : Test) (Q R : F) : Test :=
  fun P N => A ((Q \ R) ∪ P) (R ∪ N)

variable {A B Y Z : Test} {L U V P Q R S : F} {x i h j t : ℕ}
theorem Law.paid (a : Law A) (Q R : F) : Law (pay A Q R) := by
  constructor
  · intro P N X W h g
    exact a.mono (Finset.union_subset_union (by rfl) h) (Finset.union_subset_union (by rfl) g)
  · intro P N x u v
    unfold pay at *
    apply a.drop _ _ x
    · simpa only [Finset.union_insert] using u
    · simpa only [Finset.union_insert] using v

structure Split (x : ℕ) (U V : F) (A Y Z : Test) : Prop where
  left : x ∉ U
  right : x ∉ V
  sep : Disjoint U V
  req : ∀ P R, A P R → (x ∈ R ∨ Y (P ∩ U) (R ∩ U)) ∧
    (x ∈ P ∨ Z (P ∩ V) (R ∩ V))

inductive Hard : ℕ → ℕ → F → Test → Prop where
 | zero {i L A} : Law A → Hard i 0 L A
 | one {h L A} : Law A → (∀ P : F, A P ∅ → h ≤ P.card) → Hard 1 h L A
 | node {i h x U V A Y Z} : Law A → Split x U V A Y Z →
    Hard (i+2) h U Y → Hard (i+1) (h+1) V Z →
    Hard (i+2) (h+1) (insert x (U ∪ V)) A

theorem Hard.law (ha : Hard i h L A) : Law A := by cases ha <;> assumption

theorem Hard.imp (ha : Hard i h L A) (ok : Law B) (f : ∀ P R, B P R → A P R) :
    Hard i h L B := by
  cases ha with
  | zero => exact .zero ok
  | one a c => exact .one ok (fun P h => c P (f _ _ h))
  | node a d y z =>
    exact .node ok ⟨d.left,d.right,d.sep,fun P R w => d.req _ _ (f _ _ w)⟩ y z

theorem Split.minYes (s : Split x U V A Y Z)
    (left : ∀ S : F, Y S ∅ → h ≤ S.card)
    (right : ∀ S : F, Z S ∅ → 1 ≤ S.card)
    (P : F) (w : A P ∅) : h+1 ≤ P.card := by
    obtain ⟨u,v⟩ := s.req _ _ w
    simp only [Finset.notMem_empty, false_or, Finset.empty_inter] at u v
    have l := left _ u
    suffices ∃ d ∈ P, d ∉ U by
      obtain ⟨d,hd,he⟩ := this
      have sub : insert d (P ∩ U) ⊆ P := Finset.insert_subset hd Finset.inter_subset_left
      have n := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem (by simp [he])] at n
      omega
    rcases v with v|v
    · exact ⟨x,v,s.left⟩
    · have r := right _ v
      obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (P ∩ V).card by omega)
      exact ⟨d,(Finset.mem_inter.mp hd).1,Finset.disjoint_left.mp s.sep.symm (Finset.mem_inter.mp hd).2⟩

theorem Hard.minYes (ha : Hard i h L A) (P : F) (w : A P ∅) : h ≤ P.card := by
  induction ha generalizing P with
  | zero => omega
  | one a c => exact c _ w
  | @node i h x U V A Y Z a s y z left right =>
    exact s.minYes left (fun S w => by have := right S w; omega) P w

theorem Hard.reduce (ha : Hard i h L A) (jl : 1 ≤ j) (ju : j ≤ i) (tu : t ≤ h) :
    Hard j t L A := by
  induction ha generalizing j t with
  | zero a => rw [show t = 0 by omega]; exact .zero a
  | one a c =>
    rw [show j=1 by omega]
    exact .one a fun P w => le_trans tu (c _ w)
  | @node i h x U V A Y Z a s y z left right =>
    by_cases top : j = 1
    · subst j
      exact .one a fun P w => le_trans tu ((Hard.node a s y z).minYes _ w)
    cases t with
    | zero => exact .zero a
    | succ t =>
      obtain ⟨d, rfl⟩ : ∃ d, j=d+2 := ⟨j-2,by omega⟩
      exact .node a s (left (by omega) (by omega) (by omega))
        (right (by omega) (by omega) (by omega))

theorem splitCount (s : Split x U V A Y Z) (q : Q ⊆ insert x (U ∪ V)) :
    Q.card = (Q ∩ U).card + (Q ∩ V).card + if x ∈ Q then 1 else 0 := by
  have a := s.left
  have b := s.right
  have d : Disjoint (Q ∩ U) (Q ∩ V) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right s.sep
  split
  · rename_i hx
    have e : Q = insert x ((Q ∩ U) ∪ (Q ∩ V)) := by ext y; simp; grind
    conv_lhs => rw [e,Finset.card_insert_of_notMem (by simp [a,b]),Finset.card_union_of_disjoint d]
  · rename_i hx
    have e : Q = (Q ∩ U) ∪ (Q ∩ V) := by ext y; simp; grind
    conv_lhs => rw [e,Finset.card_union_of_disjoint d]
    rfl

end Screening.Rect
