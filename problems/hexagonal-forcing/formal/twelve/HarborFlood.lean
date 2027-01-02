import HarborCells

/-! Deleting a cell before or after an attachment. The side containing the common point picks up the entire new piece. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

theorem Dock.take (c : Dock A B o) (m : x ∈ A) (u : x≠p) (b : p ∈ A)
    (v : o ∈ component (A.erase p) x) :
    component ((A ∪ B).erase p) x=component (A.erase p) x ∪ B := by
  obtain ⟨f,g,h,l⟩ := flooded (mem_erase.mpr ⟨u,m⟩)
  have r : p ∉ B := fun t => (mem_erase.mp (g v)).1 (c.overlap p b t).symm
  have a : B ⊆ (A ∪ B).erase p := fun y n =>
    mem_erase.mpr ⟨fun e => r (e ▸ n),mem_union_right _ n⟩
  refine flood (mem_union_left _ f) (union_subset
    (g.trans (erase_subset_erase _ subset_union_left)) a) (merged h c.second v c.right) ?_
  intro y n z w d
  obtain ⟨ne,j⟩ := mem_erase.mp w
  by_cases t : z ∈ B
  · exact mem_union_right _ t
  have r := (mem_union.mp j).resolve_right t
  refine mem_union_left _ ?_
  have k : z ∈ A.erase p := mem_erase.mpr ⟨ne,r⟩
  rcases mem_union.mp n with n|n
  · exact l y n z k d
  rcases c.edge z r y n d.symm with e|e
  · exact e.symm ▸ v
  exact l y (e.symm ▸ v) z k d

theorem Dock.number (c : Dock A B o) (u : U ⊆ A) (m : o ∈ U) :
    (U ∪ B).card=U.card+(B.card-1) := by
  have h : U ∩ B={o} := by
    ext y
    rw [mem_singleton,mem_inter]
    exact ⟨fun b => c.overlap y (u b.1) b.2,by rintro rfl;exact ⟨m,c.right⟩⟩
  have := card_union_add_card_inter U B
  rw [h,card_singleton] at this
  have := card_pos.mpr (show B.Nonempty from ⟨_,c.right⟩)
  omega

theorem Dock.left_size (c : Dock A B o) (m : x ∈ A) (u : x≠p) (b : p ∈ A) :
    (component ((A ∪ B).erase p) x).card=(component (A.erase p) x).card+
      if o ∈ component (A.erase p) x then B.card-1 else 0 := by
  split
  next h =>
    rw [c.take m u b h]
    exact c.number ((filter_subset ..).trans (erase_subset ..)) h
  next h => rw [c.stay m u h,add_zero]

end Harbors

end Hex.Honey
