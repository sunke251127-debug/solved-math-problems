import TideSpot
import CutLoad

/-! The two component sizes at a four-cell terminal add to h+4. Each half includes the whole terminal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

variable {i j : D.Area} {t : D.Gate} {R : Finset D.Gate} {Z : Finset D.Area}

theorem opposite_cut (w : D.numRegion t=2) (c : D.IsCut i t R Z) (b : i ∈ D.adjacentAreas t) :
    ∃ j ∈ D.adjacentAreas t, D.IsCut j t (insert t Rᶜ) Zᶜ := by
  have u : (D.adjacentAreas t).card=2 := (D.area_card t).trans w
  obtain ⟨j,h,l⟩ := exists_mem_ne (show 1<(D.adjacentAreas t).card by omega) i
  have d : D.adjacentAreas t={i,j} := by
    apply (eq_of_subset_of_card_le (insert_subset b (singleton_subset_iff.mpr h)) ?_).symm
    rw [u,card_insert_of_notMem (by simpa using l.symm),card_singleton]
  have m : j ∈ Z := ((c.2.2 j t (D.at_area.mp h)).mp c.1).resolve_right (fun x => l x.1)
  refine ⟨j,h,mem_insert_self ..,by simp [m],?_⟩
  intro r x g
  rw [mem_insert,mem_compl,mem_compl,c.2.2 r x g]
  by_cases e : x=t
  · subst x
    have y := D.at_area.mpr g
    rw [d,mem_insert,mem_singleton] at y
    rcases y with rfl|rfl <;> simp [c.2.1]
  simp [e]

theorem Inc.opposite (hk : 3≤k) (a : Optimal D.A k) (b : Inc D i t p U)
    (w : (D.room t.val).card=4) :
    ∃ m, (read D.A m).Nonempty ∧ U.card+m=D.A.card+4 := by
  have y := (D.six_cells hk a.2.2.1 a.2.2.2 t).2.1
  have g := b.member
  obtain ⟨_,_,R,Z,c,rfl⟩ := b
  obtain ⟨j,h,d⟩ := opposite_cut (by omega) c g
  let V := D.sectionCells (insert t Rᶜ) Zᶜ
  refine ⟨V.card,?_,?_⟩
  · obtain ⟨q,X,v,l⟩ := Inc.exists_at h (show Books.Sections.Holds D j t V.card from ⟨_,_,d,rfl⟩)
    exact ⟨_,mem_read.mpr ⟨l,_,v.side hk a⟩⟩
  unfold V
  rw [D.section_volume hk a g c,D.section_volume hk a h d]
  have s := sum_add_sum_compl Z D.massAt
  rw [D.total_massAt hk a] at s
  omega

def BinaryFlag (p : Pt) (U : Finset Pt) :=
  ∃ X ⊆ U, X.card=4 ∧ (∃ x ∈ X, Adj p x) ∧ ∃ u ∈ patterns, WindowAt (insert p U) X u

theorem BinaryFlag.move (e : BinaryFlag p U) (F : Chart c) :
    BinaryFlag (F.f p) (U.image F.f) := by
  obtain ⟨X,v,r,⟨x,m,d⟩,u,h,s,l,G,q,b⟩ := e
  refine ⟨X.image F.f,image_subset_image v,(card_image_of_injective _ F.inj).trans r,
    ⟨_,mem_image_of_mem F.f m,F.adj d⟩,u,h,?_,_,F.comp G,?_,?_⟩
  · rw [← image_insert]
    exact image_subset_image s
  · rw [q,image_image]
    rfl
  rw [← image_insert,spots_image,b,image_image]
  rfl

theorem Side.opposite (hk : 3≤k) (a : Optimal D.A k) (s : Side D.A p U)
    (e : BinaryFlag p U) :
    ∃ m, (read D.A m).Nonempty ∧ U.card+m=D.A.card+4 := by
  obtain ⟨X,v,r,⟨x,m,d⟩,u,h,_,l,G,q,b⟩ := e
  have w : Contact D.A X p := by
    refine ⟨⟨u,h,v.trans s.sub,l,G,q,(local_spots s.sub s.pin v s.edge).trans b⟩,
      mem_inter.mpr ⟨s.pin,in_halo.mpr ⟨⟨x,m,d.symm⟩,fun z => s.away (v z)⟩⟩⟩
  obtain ⟨i,t,j,y⟩ := w.recover hk a
  rw [s.basin_eq v ⟨_,m⟩] at y
  exact y.opposite hk a (j ▸ r)

end Shores

end Hex.Honey
