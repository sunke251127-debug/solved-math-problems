import ShoreSlot

/-! An intrinsic pair of detected sides recovers both port caps, both attachments and the intact centre. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

variable {d e : ℕ} {C R J L M N : Finset Pt}

noncomputable def two (A : Finset Pt) (d e : ℕ) := read A d ∪ read A e

structure Pair (d e : ℕ) (A B S T X Y : Finset Pt) : Prop where
  first : Ray A S X
  last : Ray A T Y
  one : S.Nonempty
  other : T.Nonempty
  sep : Disjoint S T
  core : A \ (X ∪ Y)=B
  found : two A d e={S ∪ X,T ∪ Y}

theorem Pair.rev (a : Pair d e A B S T X Y) : Pair d e A B T S Y X :=
  ⟨a.last,a.first,a.other,a.one,a.sep.symm,by rw [union_comm Y,a.core],
    by rw [a.found,pair_comm]⟩

theorem Pair.diff (a : Pair d e A B S T X Y) : S ≠ T := by
  obtain ⟨x,i⟩ := a.one
  exact fun f => disjoint_left.mp a.sep i (f ▸ i)

theorem Pair.ne (a : Pair d e A B S T X Y) : S ∪ X ≠ T ∪ Y :=
  fun h => a.diff (a.first.equal a.last h).1

theorem Pair.map (a : Pair d e A B S T X Y) (F : Chart c) :
    Pair d e (A.image F.f) (B.image F.f) (S.image F.f) (T.image F.f)
      (X.image F.f) (Y.image F.f) := by
  refine ⟨a.first.map F,a.last.map F,a.one.image _,a.other.image _,?_,?_,?_⟩
  · exact (disjoint_image F.inj).mpr a.sep
  · rw [← image_union,← image_sdiff _ _ F.inj,a.core]
  rw [two,read_move,read_move,← image_union,← two,a.found,image_insert,image_singleton]
  simp only [image_union]

theorem Pair.matching (a : Pair d e A B S T X Y) (b : Pair d e A C L M R J) :
    (S=L ∧ T=M ∧ X=R ∧ Y=J) ∨ (S=M ∧ T=L ∧ X=J ∧ Y=R) := by
  have f := a.found.symm.trans b.found
  have l := Finset.ext_iff.mp f (S ∪ X)
  have r := Finset.ext_iff.mp f (T ∪ Y)
  simp only [mem_insert,mem_singleton,true_or,or_true,true_iff] at l r
  rcases l with u|u <;> rcases r with v|v
  · exact False.elim (a.ne (u.trans v.symm))
  · obtain ⟨f,g⟩ := a.first.equal b.first u
    obtain ⟨m,n⟩ := a.last.equal b.last v
    exact .inl ⟨f,m,g,n⟩
  · obtain ⟨f,g⟩ := a.first.equal b.last u
    obtain ⟨m,n⟩ := a.last.equal b.first v
    exact .inr ⟨f,m,g,n⟩
  exact False.elim (a.ne (u.trans v.symm))

theorem Pair.same (a : Pair d e A B S T X Y) (b : Pair d e A C S T R J) : X=R ∧ Y=J := by
  rcases a.matching b with q|q
  · exact q.2.2
  exact False.elim (a.diff q.1)

theorem Pair.center (a : Pair d e A B S T X Y) (b : Pair d e A C L M R J) : B=C := by
  rw [← a.core,← b.core]
  rcases a.matching b with h|h
  · rw [h.2.2.1,h.2.2.2]
  rw [h.2.2.1,h.2.2.2,union_comm R]

end Shores

end Hex.Honey
