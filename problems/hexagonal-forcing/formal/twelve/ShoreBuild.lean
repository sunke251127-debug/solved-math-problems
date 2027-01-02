import ShorePair

/-! Prove paired reconstruction from a cardinal bound, without assuming an input matching. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

variable {d e : ℕ}

theorem Ray.here (r : Ray A S X) (h : (S ∪ X).card=d) : S ∪ X ∈ read A d :=
  mem_read.mpr ⟨h,r.seen.choose,r.seen.choose_spec.1⟩

theorem Ray.split (a : Ray A S X) (b : Ray A T Y)
    (u : S.Nonempty) (s : Disjoint S T) : S ∪ X ≠ T ∪ Y := by
  intro h
  have w := (a.equal b h).1
  obtain ⟨p,i⟩ := u
  exact disjoint_left.mp s i (w ▸ i)

theorem make_pair (s : Ray (A ∪ X ∪ Y) S X) (t : Ray (A ∪ X ∪ Y) T Y)
    (u : S.Nonempty) (v : T.Nonempty) (j : Disjoint S T)
    (a : Disjoint A X) (b : Disjoint A Y)
    (m : (S ∪ X).card=d) (n : (T ∪ Y).card=e)
    (h : (two (A ∪ X ∪ Y) d e).card≤2) :
    Pair d e (A ∪ X ∪ Y) A S T X Y := by
  refine ⟨s,t,u,v,j,?_,?_⟩
  · rw [union_assoc,union_sdiff_cancel_right (disjoint_union_right.mpr ⟨a,b⟩)]
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_union_left _ (s.here m)) (singleton_subset_iff.mpr
      (mem_union_right _ (t.here n)))
  rw [card_insert_of_notMem (by simpa only [mem_singleton] using s.split t u j),card_singleton]
  exact h

theorem two_same (A : Finset Pt) (m : ℕ) : two A m m=read A m := union_idempotent _

end Shores

end Hex.Honey
