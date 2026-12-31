import ShoreCensus

/-! Scan the whole drawing once. Each occupied neighbour in a genuine window selects one specific side, including the cases in which several sides share a contact cell. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

def Contact (A X : Finset Pt) (p : Pt) :=
  (∃ u ∈ patterns, WindowAt A X u) ∧ p ∈ spots A X

noncomputable def basin (A X : Finset Pt) (p : Pt) :=
  X.biUnion (component (A.erase p))

theorem Inc.contact {i : D.Area} {t : D.Gate} (hk : 3≤k) (a : Optimal D.A k)
    (h : Inc D i t p U) : Contact D.A (D.room t.val) p := by
  obtain ⟨m,⟨x,r,b⟩,R,S,c,rfl⟩ := h
  exact ⟨pattern_here (by omega) a t,mem_inter.mpr ⟨D.area_sub i m,
    in_halo.mpr ⟨⟨x,r,b.symm⟩,fun w => disjoint_left.mp (D.shore_off c) m (D.shore_ends c w)⟩⟩⟩

theorem Side.basin_eq (s : Side A p U) (w : X ⊆ U) (b : X.Nonempty) : basin A X p=U := by
  ext y
  rw [basin,mem_biUnion]
  constructor
  · rintro ⟨x,m,i⟩
    rwa [s.component_eq (w m)] at i
  obtain ⟨x,m⟩ := b
  exact fun i => ⟨x,m,by rwa [s.component_eq (w m)]⟩

theorem Inc.basin_eq {i : D.Area} {t : D.Gate} (hk : 3≤k) (a : Optimal D.A k)
    (h : Inc D i t p U) : basin D.A (D.room t.val) p=U := by
  apply (h.side hk a).basin_eq
  · obtain ⟨_,_,R,S,c,rfl⟩ := h
    exact D.shore_ends c
  obtain ⟨x,m,_⟩ := h.2.1
  exact ⟨x,m⟩

theorem Contact.recover (hk : 3≤k) (a : Optimal D.A k) (h : Contact D.A X p) :
    ∃ i t, D.room t.val=X ∧ Inc D i t p (basin D.A X p) := by
  obtain ⟨⟨u,b,c⟩,m⟩ := h
  obtain ⟨t,rfl⟩ := detect (D:=D) (by omega) a b c
  obtain ⟨v,w⟩ := mem_inter.mp m
  obtain ⟨⟨x,q,d⟩,e⟩ := in_halo.mp w
  have r : p ∈ D.rest := by
    refine mem_sdiff.mpr ⟨v,?_⟩
    intro n
    obtain ⟨l,y⟩ := D.terminals.at_all.mp n
    have z := D.terminals.unique_adj (show x ∈ D.terminals.set t from q) y d
    subst l
    exact e y
  obtain ⟨i,j⟩ := zone_here r
  have l : i ∈ D.adjacentAreas t :=
    D.at_area.mpr ((D.split.at_i i t).mpr ((D.split.adj i t).mpr ⟨p,j,x,q,d.symm⟩))
  obtain ⟨R,S,g⟩ := D.tree_cut l
  have h : Inc D i t p (D.sectionCells R S) := ⟨j,⟨x,q,d.symm⟩,R,S,g,rfl⟩
  exact ⟨i,t,rfl,by rwa [h.basin_eq hk a]⟩

end Shores

end Hex.Honey
