import GablePin

/-! The two wings are complements of detected sides. Their centre is the intersection of the two sides. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Gable
open World Grow Grow.Rooms Pendants
variable {A B C S T X Y Z U W R L J K : Finset Pt} {p q : Pt}
  {k l m n d e : ℕ} {c : Bool} {F : Chart c}

structure Dual (d e : ℕ) (A B S T X Y : Finset Pt) : Prop where
  first : Wing A S X
  last : Wing A T Y
  fst : X.card+ d=A.card
  snd : Y.card+ e=A.card
  diff : A \ X≠A \ Y
  core : A \ (X ∪ Y)=B
  found : two A d e={A \ X,A \ Y}

theorem Dual.map (w : Dual d e A B S T X Y) (F : Chart c) :
    Dual d e (A.image F.f) (B.image F.f) (S.image F.f) (T.image F.f)
      (X.image F.f) (Y.image F.f) := by
  refine ⟨w.first.map F,w.last.map F,?_,?_,?_,?_,?_⟩
  · simpa only [card_image_of_injective _ F.inj] using w.fst
  · simpa only [card_image_of_injective _ F.inj] using w.snd
  · rw [← image_sdiff _ _ F.inj,← image_sdiff _ _ F.inj]
    intro h
    exact w.diff ((F.unimage _).symm.trans ((congrArg (fun V : Finset Pt => V.image F.inverse.f) h).trans
      (F.unimage _)))
  · rw [← image_union,← image_sdiff _ _ F.inj,w.core]
  rw [two,read_move,read_move,← image_union,← two,w.found,image_insert,image_singleton,
    image_sdiff _ _ F.inj,image_sdiff _ _ F.inj]

theorem Dual.matching (a : Dual d e A B S T X Y) (b : Dual d e A C L J U W) :
    (S=L ∧ T=J ∧ X=U ∧ Y=W) ∨ (d=e ∧ S=J ∧ T=L ∧ X=W ∧ Y=U) := by
  have f := a.found.symm.trans b.found
  have l := Finset.ext_iff.mp f (A \ X)
  have r := Finset.ext_iff.mp f (A \ Y)
  simp only [mem_insert,mem_singleton,true_or,or_true,true_iff] at l r
  rcases l with u|u <;> rcases r with v|v
  · exact False.elim (a.diff (u.trans v.symm))
  · obtain ⟨g,h⟩ := a.first.same b.first u
    obtain ⟨m,n⟩ := a.last.same b.last v
    exact .inl ⟨g,m,h,n⟩
  · obtain ⟨g,h⟩ := a.first.same b.last u
    obtain ⟨m,n⟩ := a.last.same b.first v
    have x := a.fst
    rw [h] at x
    exact .inr ⟨by have := b.snd;omega,g,m,h,n⟩
  exact False.elim (a.diff (u.trans v.symm))

theorem build (s : Wing (B ∪ X ∪ Y) S X) (t : Wing (B ∪ X ∪ Y) T Y)
    (a : Disjoint B X) (b : Disjoint B Y) (q : S≠T)
    (m : X.card+d=(B ∪ X ∪ Y).card) (n : Y.card+e=(B ∪ X ∪ Y).card)
    (h : (two (B ∪ X ∪ Y) d e).card≤2) :
    Dual d e (B ∪ X ∪ Y) B S T X Y := by
  have i : (B ∪ X ∪ Y) \ X ≠ (B ∪ X ∪ Y) \ Y := fun y => q (s.same t y).1
  refine ⟨s,t,m,n,i,?_,?_⟩
  · rw [union_assoc,union_sdiff_cancel_right (disjoint_union_right.mpr ⟨a,b⟩)]
  symm
  apply eq_of_subset_of_card_le
  · have x := s.here (d:=d) (by rw [card_sdiff_of_subset s.sub];omega)
    have y := t.here (d:=e) (by rw [card_sdiff_of_subset t.sub];omega)
    exact insert_subset (mem_union_left _ x) (singleton_subset_iff.mpr (mem_union_right _ y))
  rw [card_insert_of_notMem (by simpa only [mem_singleton] using i),card_singleton]
  exact h

end Shores.Gable
end Hex.Honey
