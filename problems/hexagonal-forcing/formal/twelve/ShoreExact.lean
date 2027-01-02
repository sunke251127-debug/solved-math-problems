import ShoreMark

/-! The coordinate definition of a side is equivalent to an actual incidence with its terminal half of the cut. The incidence is unique. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

def Inc (D : World) (i : D.Area) (t : D.Gate) (p : Pt) (U : Finset Pt) :=
  p ∈ i.val ∧ (∃ x ∈ D.room t.val, Adj p x) ∧
    ∃ R S, D.IsCut i t R S ∧ D.sectionCells R S=U

variable {i j : D.Area} {t u : D.Gate}

theorem Inc.member (e : Inc D i t p U) : i ∈ D.adjacentAreas t := by
  obtain ⟨x,r,h⟩ := e.2.1
  exact D.at_area.mpr ((D.split.at_i i t).mpr ((D.split.adj i t).mpr ⟨_,e.1,x,r,h⟩))

theorem Inc.side (hk : 3≤k) (a : Optimal D.A k) (e : Inc D i t p U) : Side D.A p U := by
  obtain ⟨m,⟨x,r,h⟩,R,S,b,rfl⟩ := e
  have v := D.shore_sub R S
  have s := D.area_sub i m
  have g := D.shore_ends b
  have f := D.shore_pin hk a b m r h
  refine ⟨v,s,disjoint_left.mp (D.shore_off b) m,D.shore_link b,f,
    D.room t.val,g,⟨_,r,h⟩,?_⟩
  obtain ⟨w,l,_,c,F,n,z⟩ := pattern_here (by omega) a t
  exact ⟨w,l,g.trans (subset_insert ..),c,F,n,(local_spots v s g f).symm.trans z⟩

theorem side_iff (hk : 3≤k) (a : Optimal D.A k) :
    Side D.A p U ↔ ∃ i t, Inc D i t p U := by
  refine ⟨fun e => ?_,fun ⟨_,_,z⟩ => z.side hk a⟩
  obtain ⟨t,v,x,r,h⟩ := side_spot e hk a
  have b : p ∈ D.rest := by
    refine mem_sdiff.mpr ⟨e.pin,?_⟩
    intro n
    obtain ⟨w,g⟩ := D.terminals.at_all.mp n
    have l := D.terminals.unique_adj g (show x ∈ D.terminals.set t from r) h
    subst w
    exact e.away (v g)
  obtain ⟨i,m⟩ := zone_here b
  have y : i ∈ D.adjacentAreas t :=
    D.at_area.mpr ((D.split.at_i i t).mpr ((D.split.adj i t).mpr ⟨_,m,x,r,h⟩))
  obtain ⟨R,S,f⟩ := D.tree_cut y
  exact ⟨i,t,m,⟨_,r,h⟩,R,S,f,(D.shore_component hk a f m r h).symm.trans
      (e.component_eq (v r))⟩

theorem Inc.unique (e : Inc D i t p U) (f : Inc D j u p U) : i=j ∧ t=u := by
  refine ⟨(regions D.rest).unique_cell e.1 f.1,?_⟩
  obtain ⟨m,⟨x,r,h⟩,R,S,b,rfl⟩ := e
  obtain ⟨d,⟨y,q,g⟩,R',S',l,w⟩ := f
  have v : y ∈ D.sectionCells R S := w ▸ D.shore_ends l q
  have z := D.shore_edge b v (D.area_sub i m) g.symm (disjoint_left.mp (D.shore_off b) m)
  exact D.terminals.unique_cell z.1 q

end Shores

end Hex.Honey
