import MedianPatch

/-! A buffer is obtained by removing a side and at most two contact cells. This leaves a connected majority, even for a side of 44 cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {c : Bool} {F : Chart c}


def Guarded (A B X : Finset Pt) :=
  (∀ x ∈ X, ∀ y ∈ A, Adj x y → y ∉ B → y ∈ X) ∧
  2*X.card<A.card ∧ ∃ V, V ⊆ A ∧ Meets V ∧ A.card<2*V.card ∧ Apart X V

theorem guard_cover
    (t : ∀ p ∈ A, p ∉ B → ∃ X, p ∈ X ∧ Guarded A B X) : Buffered A B := by
  apply buffered_of_sides
  intro p m n
  obtain ⟨X,h,u,k,V,v,l,b,w⟩ := t p m n
  exact ⟨X,V,h,u,k,v,l,b,w⟩

theorem guard (e : A=B ∪ X ∪ Y) (r : A.card=101)
    (d : X.card≤44) (f : S.card≤2) (l : Meets ((B \ S) ∪ Y))
    (z : Apart (B \ S) X) (w : Apart X Y) : Guarded A B X := by
  refine ⟨?_,by omega,(B \ S) ∪ Y,?_,l,?_,z.symm.add w⟩
  · intro x h y m t k
    rw [e] at m
    exact (mem_union.mp ((mem_union.mp m).resolve_right (fun a => w _ h _ a (.inr t)))).resolve_left k
  · rw [e]
    exact union_subset_union (sdiff_subset.trans subset_union_left) (Subset.refl _)
  have t : A ⊆ (B \ S) ∪ Y ∪ (X ∪ S) := by
    rw [e]
    intro p m
    simp only [mem_union,mem_sdiff] at m ⊢
    tauto
  have := (card_le_card t).trans (card_union_le ..)
  have := card_union_le X S
  omega

theorem side_meets (l : Meets B) (t : Meets (T ∪ Y)) (s : T ⊆ B) (a : T.Nonempty) :
    Meets (B ∪ Y) := by
  obtain ⟨x,i⟩ := a
  intro P step u h f v g
  have hi (y) (m : y ∈ T ∪ Y) : y ∈ B ∪ Y :=
    (union_subset_union s (Subset.refl Y)) m
  have base (y) (m : y ∈ B ∪ Y) : P y ↔ P x := by
    rcases mem_union.mp m with n|n
    · have z : ∀ u ∈ B, ∀ v ∈ B, Adj u v → P u → P v :=
        fun _ p _ q => step _ (mem_union_left _ p) _ (mem_union_left _ q)
      exact ⟨fun h => l P z _ n h _ (s i),fun h => l P z _ (s i) h _ n⟩
    have z : ∀ u ∈ T ∪ Y, ∀ v ∈ T ∪ Y, Adj u v → P u → P v :=
      fun _ p _ q => step _ (hi _ p) _ (hi _ q)
    have w : y ∈ T ∪ Y := mem_union_right _ n
    have j : x ∈ T ∪ Y := mem_union_left _ i
    exact ⟨fun h => t P z _ w h _ j,fun h => t P z _ j h _ w⟩
  exact (base v g).mpr ((base u h).mp f)

end Hex.Honey
