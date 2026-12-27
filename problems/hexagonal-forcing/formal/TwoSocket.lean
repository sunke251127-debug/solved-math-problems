import QuietChange

/-! A lower bound for every relative placement of two independent
attachments. The central part carries only a conditional pin bound. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A D S T : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V}

structure Central (A S T : Finset Pt) (b c : Bool) (k : ℕ) : Prop where
  flat : Flat A
  one : Flat S
  two : Flat T
  lsub : S ⊆ A
  rsub : T ⊆ A
  separate : Apart S T
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧ Held P (verts S) ∧ Held P (verts T) ∧
    Permits P (verts S) b ∧ Permits P (verts T) c ∧ FixedCost P (verts S ∪ verts T) k

structure Limb (S X : Finset Pt) (b : Bool) (l : ℕ) : Prop where
  flat : Flat (S ∪ X)
  clear : Disjoint S X
  witness : ∃ Q : Patch, Q.C=areaOf (S ∪ X) ∧ Perfect Q ∧ UniformOn Q (verts S) ∧
    OpenCost Q (verts S) b l

theorem needed_optimum {A : Finset Pt} (hk : 1 ≤ k) (z : A.card=H k)
    (t : Flat A) (e : P.C=areaOf A) (p : Perfect P) (u : Need P k) : Optimal A k := by
  obtain ⟨D,d,x,y,s,w⟩ := Sized.force (P:=P) (h:=H k) ⟨A,z,e,t⟩ p u
  have m : D=A := by ext v;exact Iff.of_eq (congrFun (d.symm.trans e) v)
  subst D
  have j := (graph_minimum (k:=forcing A) (by omega)).2 A x y rfl
  exact ⟨x,y,le_antisymm (by_contra fun u => by have := strict_H (lt_of_not_ge u);omega) w,z⟩

theorem disjoint_patch (z : Disjoint S X) (w : Apart (A \ S) X) :
    Disjoint A X := by
  apply disjoint_left.mpr
  intro p m t
  by_cases h : p ∈ S
  · exact disjoint_left.mp z h t
  exact disjoint_left.mp w.disj (mem_sdiff.mpr ⟨m,h⟩) t

theorem Central.fork (a : Central A S T b c k) (x : Limb S X b l) (y : Limb T Y c m)
    (u : Apart (A \ S) X) (v : Apart (A \ T) Y) (w : Apart X Y)
    (positive : 1 ≤ k+l+m) (count : A.card+X.card+Y.card=H (k+l+m)) :
    Optimal (A ∪ X ∪ Y) (k+l+m) := by
  obtain ⟨P,p,pf,h1,h2,z1,z2,cost⟩ := a.witness
  obtain ⟨Q,q,qf,s1,c1⟩ := x.witness
  obtain ⟨R,r,rf,s2,c2⟩ := y.witness
  have xy := CommonDisk.meet a.one a.lsub u
  have v' : Apart ((A ∪ X) \ T) Y := by
    apply (v.symm.add w.symm).symm.sub
    intro i hi
    obtain ⟨g,n⟩ := mem_sdiff.mp hi
    exact mem_union.mpr ((mem_union.mp g).imp_left (fun h => mem_sdiff.mpr ⟨h,n⟩))
  have yz := CommonDisk.meet a.two (a.rsub.trans subset_union_left) v'
  have eq1 : A ∪ (S ∪ X)=A ∪ X := by rw [← union_assoc,union_eq_left.mpr a.lsub]
  have eq2 : A ∪ X ∪ (T ∪ Y)=A ∪ X ∪ Y := by
    rw [← union_assoc,union_eq_left.mpr (a.rsub.trans subset_union_left)]
  have f := xy.join a.flat x.flat
  rw [eq1] at f
  have j := yz.join f y.flat
  rw [eq2] at j
  have b1 := xy.overlap_at p q pf qf h1 s1
  have west : ∀ i ∈ verts T, Live P.C i := by
    intro i hi
    rw [p,← live_repr]
    exact verts_mono a.rsub hi
  have first := b1.add z1 cost c1 west a.separate.vertices
  have oe := overlay_cells (U:=verts S) p q
  rw [eq1] at oe
  have b2 := yz.overlap_at oe r b1.perfect rf (b1.hold_next h2 west a.separate.vertices) s2
  have base : FixedCost (overlay P Q (verts S)) (verts T ∪ ∅) (k+l) := by simpa using first
  have second := b2.add (b1.permit_next z2 west a.separate.vertices) base c2
    (by simp) (by simp)
  have endp := overlay_cells (U:=verts T) oe r
  rw [eq2] at endp
  refine needed_optimum positive ?_ j endp b2.perfect second.need
  have ax := disjoint_patch x.clear u
  have ay := disjoint_patch y.clear v
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ay,w.disj⟩),
    card_union_of_disjoint ax,count]

end Hex.Honey
