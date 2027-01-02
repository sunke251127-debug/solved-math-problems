import AsterClips
import StarPairs

/-! Every optimum in row 21 occurs in the list of compatible quadruples, after putting the short wing at the first post. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
open World Books Grow

namespace Aster
variable {A B : Finset Pt} {D : World} {i j r : D.Area} {t u : D.Gate}
  {s p : Seat} {b : Bool} {F : Chart b} {X Y Z W : List Pt}

theorem whole (a : Optimal D.A 10) (m : r ∈ D.hubs)
    (b : D.clip r=hubCells.toFinset.image F.f)
    (u : Wing D r F postA X 5) (v : Wing D r F postB Y 22)
    (w : Wing D r F postC Z 22) (q : Wing D r F south4 W 22) :
    Clear4 X Y Z W ∧ D.A=(starList X Y Z W).toFinset.image F.f := by
  have ab := Wing.apart u v (by decide +kernel)
  have ac := Wing.apart u w (by decide +kernel)
  have ad := Wing.apart u q (by decide +kernel)
  have bc := Wing.apart v w (by decide +kernel)
  have bd := Wing.apart v q (by decide +kernel)
  have cd := Wing.apart w q (by decide +kernel)
  refine ⟨⟨Apart.back F ab,Apart.back F ac,Apart.back F ad,Apart.back F bc,
    Apart.back F bd,Apart.back F cd⟩,?_⟩
  simp only [starList,List.toFinset_append,image_union,← b]
  symm
  apply eq_of_subset_of_card_le
    (union_subset (union_subset (union_subset (union_subset
      (D.clip_card (D.optimal_compact (by decide) a r)).1 u.sub) v.sub) w.sub) q.sub)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
       ⟨disjoint_union_left.mpr ⟨q.dis,ad.disj⟩,bd.disj⟩,cd.disj⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
       ⟨w.dis,ac.disj⟩,bc.disj⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨v.dis,ab.disj⟩),
    card_union_of_disjoint u.dis,u.size,v.size,w.size,q.size,
    (D.clip_counts (by decide) a r).2.1 m,a.2.2.2,formula]
  decide

def population (d : Desk12) := d.candidates.map Quad12.draw

structure Lists (d : Desk12) : Prop where
  ax : d.a.map Panel.cells=side2A
  by' : d.b.map Panel.cells=side6B
  cz : d.c.map Panel.cells=side6C
  dw : d.d.map Panel.cells=side6D

theorem cover {d : Desk12} (p : d.Exhaustive) (l : Lists d) (h : Kind A) :
    Within (population d) A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  obtain ⟨r,t,z⟩ := layout (D:=D) h
  obtain ⟨i,j,_⟩ := z.short
  obtain ⟨_,F,b,v,w⟩ := D.with_entry (by decide) z.optimal z.hub j.parent
  obtain ⟨X,x,u⟩ := short_wing z b v
  obtain ⟨Y,y,g⟩ := ordinary z b v w (by decide +kernel) (by decide +kernel) side6B_pass
  obtain ⟨Z,a,e⟩ := ordinary z b v w (by decide +kernel) (by decide +kernel) side6C_pass
  obtain ⟨W,s,q⟩ := ordinary z b v w (by decide +kernel) (by decide +kernel) side6D_pass
  obtain ⟨f,k⟩ := whole z.optimal z.hub b u g e q
  rw [← l.ax] at x
  rw [← l.by'] at y
  rw [← l.cz] at a
  rw [← l.dw] at s
  obtain ⟨X,hx,rfl⟩ := List.mem_map.mp x
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp y
  obtain ⟨Z,ha,rfl⟩ := List.mem_map.mp a
  obtain ⟨W,hs,rfl⟩ := List.mem_map.mp s
  have c := p.mem (q:=⟨X,Y,Z,W⟩) ⟨hx,hy,ha,hs,f⟩
  exact ⟨_,List.mem_map.mpr ⟨_,c,rfl⟩,_,F,k⟩

end Aster
end Hex.Honey
