import Unspent

/-! Attach a terminal leaf at one socket of a tile and preserve the cost at the other socket. No new matching calculation for the composite piece is required. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T U W X Y : Finset Pt} {P Q R : Patch} {b c d : Bool}
variable {k l m : ℕ} {Z J : Finset V} {f : State}


structure ReadyTail (A S : Finset Pt) (b : Bool) (k : ℕ) : Prop where
  flat : Flat A
  one : Flat S
  sub : S ⊆ A
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧
    Permits P (verts S) b ∧ FixedCost P (verts S) k

structure SingleBlock (A : Finset Pt) : Prop where
  flat : Flat A
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧ UniformOn P (verts A)

theorem Central.reverse (p : Central A S T b c k) : Central A T S c b k := by
  obtain ⟨P,e,m,x,y,h,g,t⟩ := p.witness
  exact ⟨p.flat,p.two,p.one,p.rsub,p.lsub,p.separate.symm,P,e,m,y,x,g,h,by
    rwa [union_comm]⟩

theorem Central.prepare (a : Central A S T b c k) (q : Limb T X c l)
    (z : Apart (A \ T) X) : ReadyTail (A ∪ X) S b (k+l) := by
  obtain ⟨P,p,e,_,h,y,t,f⟩ := a.witness
  obtain ⟨Q,w,m,r,u⟩ := q.witness
  have d := CommonDisk.meet a.two a.rsub z
  have i := d.overlap_at p w e m h r
  have v : ∀ x ∈ verts S, Live P.C x := by
    intro x b
    rw [p,← live_repr]
    exact verts_mono a.lsub b
  have g := a.separate.symm.vertices
  have c := overlay_cells (U:=verts T) p w
  have l := d.join a.flat q.flat
  rw [← union_assoc,union_eq_left.mpr a.rsub] at c l
  rw [union_comm (verts S)] at f
  exact ⟨l,a.one,a.lsub.trans subset_union_left,_,c,i.perfect,
    i.permit_next y v g,i.add t f u v g⟩

theorem ReadyTail.terminal (p : ReadyTail A S b k) (q : SingleBlock B)
    (d : CommonDisk A B S) (m : T ⊆ B) (z : Disjoint T X) (e : A ∪ B=T ∪ X) :
    BranchCredit T X b k := by
  obtain ⟨P,v,a,l,f⟩ := p.witness
  obtain ⟨Q,w,r,g⟩ := q.witness
  have u : S ⊆ B := by
    intro x h
    exact d.right h
  have i := d.overlap_at v w a r l.closed
    (fun _ h _ x _ y => g _ h _ (verts_mono u x) _ (verts_mono u y))
  have t := d.join p.flat q.flat
  have j := overlay_cells (U:=verts S) v w
  rw [e] at t j
  have h : ∀ x ∈ verts T, Live Q.C x := by
    intro x b
    rw [w,← live_repr]
    exact verts_mono m b
  exact ⟨t,z,_,j,i.perfect,fun f a _ x _ y => g _ (i.legal.mp a).2 _
    (verts_mono m x) _ (verts_mono m y),fun _ a => i.free_terminal f l h a⟩

end Hex.Honey
