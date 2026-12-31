import GablePair

/-! Gluing a six-cell centre and recovering the two branch complements at order ten. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Gable
open World Grow Grow.Rooms Pendants
variable {A B C S T X Y Z U W R L J K : Finset Pt} {p q : Pt}
  {k l m n d e : ℕ} {c : Bool} {F : Chart c}

structure Lane (A Z S T X Y : Finset Pt) (k l m : ℕ) : Prop where
  base : SupportedPivot A Z true k
  left : LockedArm S X true l
  right : LockedArm T Y true m
  within : S ⊆ Z
  inside : T ⊆ Z
  clearX : Apart (A \ S) X
  clearY : Apart (A \ T) Y
  apart : Apart X Y

theorem Lane.rev (a : Lane A Z S T X Y k l m) : Lane A Z T S Y X k m l :=
  ⟨a.base,a.right,a.left,a.inside,a.within,a.clearY,a.clearX,a.apart.symm⟩

theorem Lane.far (a : Lane A Z S T X Y k l m) : Apart ((A ∪ X) \ T) Y := by
  apply (a.clearY.symm.add a.apart.symm).symm.sub
  intro i hi
  obtain ⟨g,n⟩ := mem_sdiff.mp hi
  exact mem_union.mpr ((mem_union.mp g).imp_left (fun h => mem_sdiff.mpr ⟨h,n⟩))

theorem Lane.free (a : Lane A Z S T X Y k l m) : Disjoint A X :=
  disjoint_patch a.left.clear a.clearX

theorem Lane.pass (a : Lane A Z S T X Y k l m)
    (z : Marked (A ∪ X ∪ Y) Z) (o : T.Nonempty) (h : Neck T Y p) :
    Wing (A ∪ X ∪ Y) T Y := by
  have b := a.base.add a.left a.within a.clearX
  exact take_wing z b.sub a.inside o h b.flat.linked
    (disjoint_union_left.mpr ⟨a.rev.free,a.apart.disj⟩) a.far

theorem Lane.certify (a : Lane A Z S T X Y k l m) (z : Z.card=6)
    (s : S.Nonempty) (t : T.Nonempty) (f : Neck S X p) (g : Neck T Y q)
    (d : A.card+X.card+Y.card=84) (e : m+(l+k)=10) :
    Optimal (A ∪ X ∪ Y) 10 ∧ HasTriple (A ∪ X ∪ Y) ∧
      Wing (A ∪ X ∪ Y) S X ∧ Wing (A ∪ X ∪ Y) T Y := by
  have v := (a.base.add a.left a.within a.clearX).add a.right a.inside a.far
  rw [e] at v
  have n : (A ∪ X ∪ Y).card=H 10 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨a.rev.free,a.apart.disj⟩),
      card_union_of_disjoint a.free,d,formula]
    decide
  obtain ⟨o,j,w⟩ := marked v (by decide) n z
  refine ⟨o,j,?_,a.pass w t g⟩
  rw [union_right_comm] at w ⊢
  exact a.rev.pass w s f

end Shores.Gable
end Hex.Honey
