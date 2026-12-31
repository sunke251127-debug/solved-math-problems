import TrioRead

/-! Recognize a triad on the actual drawing from its three rays, without inspecting all other contacts. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores
open Books
variable {A X Y Z S T U : Finset Pt}

theorem tri_set (x : Ray A S X) (y : Ray A T Y) (z : Ray A U Z)
    (s : S.Nonempty) (t : T.Nonempty) (st : Disjoint S T) (su : Disjoint S U)
    (tu : Disjoint T U) :
    ({S ∪ X,T ∪ Y,U ∪ Z} : Finset (Finset Pt)).card=3 := by
  have a := x.split y s st
  have b := x.split z s su
  have c := y.split z t tu
  simp [a,b,c]

theorem tri_bound (a : Optimal A 10) : (two A 24 20).card≤3 :=
  (card_union_le _ _).trans (tri_read a).1

theorem make_three (a : Optimal (A ∪ X ∪ Y ∪ Z) 10)
    (x : Ray (A ∪ X ∪ Y ∪ Z) S X) (y : Ray (A ∪ X ∪ Y ∪ Z) T Y)
    (z : Ray (A ∪ X ∪ Y ∪ Z) U Z)
    (s : S.Nonempty) (t : T.Nonempty) (st : Disjoint S T) (su : Disjoint S U)
    (tu : Disjoint T U) (g : Disjoint A X) (h : Disjoint A Y) (k : Disjoint A Z)
    (i : (S ∪ X).card=24 ∨ (S ∪ X).card=20)
    (j : (T ∪ Y).card=24) (l : (U ∪ Z).card=24) :
    Triad 24 20 (A ∪ X ∪ Y ∪ Z) A S T U X Y Z ∧ 3≤(two (A ∪ X ∪ Y ∪ Z) 24 20).card := by
  have n := tri_set x y z s t st su tu
  have e : two (A ∪ X ∪ Y ∪ Z) 24 20={S ∪ X,T ∪ Y,U ∪ Z} := by
    symm
    apply eq_of_subset_of_card_le _ ((tri_bound a).trans n.ge)
    exact insert_subset (mem_union.mpr (i.imp x.here x.here))
      (insert_subset (mem_union_left _ (y.here j)) (singleton_subset_iff.mpr
        (mem_union_left _ (z.here l))))
  refine ⟨⟨x,y,z,?_,e⟩,by rw [e,n]⟩
  rw [union_assoc A,union_assoc A,union_sdiff_cancel_right
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨g,h⟩,k⟩)]

theorem all_long (a : Optimal A 10) (x : Ray A S X) (y : Ray A T Y) (z : Ray A U Z)
    (s : S.Nonempty) (t : T.Nonempty) (st : Disjoint S T) (su : Disjoint S U)
    (tu : Disjoint T U) (i : (S ∪ X).card=24) (j : (T ∪ Y).card=24) (l : (U ∪ Z).card=24)
    (h : 17≤(read A 2).card) : Exhibits A (sheet 15) := by
  apply (triple_read a).2.1.mp
  refine ⟨?_,h⟩
  rw [← tri_set x y z s t st su tu]
  exact card_le_card (insert_subset (x.here i)
    (insert_subset (y.here j) (singleton_subset_iff.mpr (z.here l))))

end Shores
end Hex.Honey
