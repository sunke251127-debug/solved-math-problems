import SeatsReady
import ThreeExits
import NoNest

/-! The two ordinary leaves have zero-weight sockets. Only the long branch has a nonconstant charge at the central area. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T U W X Y : Finset Pt} {P Q R : Patch} {b c d : Bool}


structure ForkPriceCore (A S T U : Finset Pt) (b c d : Bool) : Prop where
  flat : Flat A
  long : Flat S
  left : Flat T
  right : Flat U
  sub : S ⊆ A
  west : T ⊆ A
  east : U ⊆ A
  sw : Apart S T
  se : Apart S U
  we : Apart T U
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧
    Held P (verts S) ∧ Held P (verts T) ∧ Held P (verts U) ∧
    Permits P (verts S) b ∧ Permits P (verts T) c ∧ Permits P (verts U) d ∧
    ∀ f, Legal P f → HeldAt P (verts S ∪ (verts T ∪ verts U)) (2-toll (verts S) b f) f

structure Stem12 (A B T U : Finset Pt) (c d : Bool) : Prop where
  central : Central B T U c d 6
  opens : ∃ P Q : Patch, P.C=areaOf A ∧ Perfect P ∧ Q.C=areaOf B ∧ Perfect Q ∧
    StateWindow P Q ∧ Held Q (verts T) ∧ Held Q (verts U)

theorem ForkPriceCore.first (a : ForkPriceCore A S T U b c d)
    (x : BranchCredit S W b 4) (h : Apart (A \ S) W) (u : SolidOn A S) :
    Stem12 A (A ∪ W) T U c d := by
  obtain ⟨P,p,m,h₁,h₂,h₃,s₁,s₂,s₃,f⟩ := a.witness
  obtain ⟨Q,q,n,l,r⟩ := x.witness
  have t := CommonDisk.meet a.long a.sub h
  have g := t.overlap_at p q m n h₁ l
  have e : A ∪ (S ∪ W)=A ∪ W := by rw [← union_assoc,union_eq_left.mpr a.sub]
  have flat := t.join a.flat x.flat
  have o := overlay_cells (U:=verts S) p q
  rw [e] at o flat
  have L : ∀ i ∈ verts T, Live P.C i := by
    intro i j
    rw [p,← live_repr]
    exact verts_mono a.west j
  have R : ∀ i ∈ verts U, Live P.C i := by
    intro i j
    rw [p,← live_repr]
    exact verts_mono a.east j
  have y := g.hold_next h₂ L a.sw.vertices
  have z := g.hold_next h₃ R a.se.vertices
  refine ⟨⟨flat,a.left,a.right,a.west.trans subset_union_left,a.east.trans subset_union_left,
    a.we,_,o,g.perfect,y,z,g.permit_next s₂ L a.sw.vertices,
    g.permit_next s₃ R a.se.vertices,?_⟩,
    P,_,p,m,o,g.perfect,g.window (u.obtain p m),y,z⟩
  intro v k
  obtain ⟨left,right⟩ := g.legal.mp k
  have step := g.add_at k s₁ (f v left) (r v right)
    (fun i j => (mem_union.mp j).elim (L i) (R i))
    (disjoint_union_right.mpr ⟨a.sw.vertices,a.se.vertices⟩)
  exact fun J j => step J (by omega)

end Hex.Honey
