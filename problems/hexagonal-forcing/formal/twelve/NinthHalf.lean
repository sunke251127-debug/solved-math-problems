import LongBoard

/-! A one-sided credit. The left contact contributes nothing at the
centre. The right contact may supply one pin in its active state. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S T X Y : Finset Pt} {k l m : ℕ} {b c : Bool}

structure HalfCredit (A S T : Finset Pt) (b c : Bool) (k : ℕ) : Prop where
  flat : Flat A
  one : Flat S
  two : Flat T
  lsub : S ⊆ A
  rsub : T ⊆ A
  separate : Apart S T
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧ Held P (verts S) ∧ Held P (verts T) ∧
    Permits P (verts S) b ∧ Permits P (verts T) c ∧ ∀ f, Legal P f →
      HeldAt P (verts S ∪ verts T) (k-toll (verts T) c f) f

theorem HalfCredit.fork (a : HalfCredit A S T b c k) (x : Limb S X b l) (y : BranchCredit T Y c m)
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
  have oe := overlay_cells (U:=verts S) p q
  rw [eq1] at oe
  have b2 := yz.overlap_at oe r b1.perfect rf (b1.hold_next h2 west a.separate.vertices) s2
  have endp := overlay_cells (U:=verts T) oe r
  rw [eq2] at endp
  have fee : Need (overlay (overlay P Q (verts S)) R (verts T)) (k+l+m) := by
    intro f h s t
    obtain ⟨h₁,h₂⟩ := b2.legal.mp h
    obtain ⟨h₀,h₃⟩ := b1.legal.mp h₁
    have first := b1.add_at h₁ z1 (cost f h₀) (c1 f h₃) west a.separate.vertices
    have second := b2.add_at (Z:=∅) h (b1.permit_next z2 west a.separate.vertices)
      (k:=k-toll (verts T) c f + l)
      (by simpa using first) (c2 f h₂) (by simp) (by simp)
    obtain ⟨g,o,i,w,_⟩ := second s (by omega)
    exact ⟨g,o,i,w⟩
  refine needed_optimum positive ?_ j endp b2.perfect fee
  have ax := disjoint_patch x.clear u
  have ay := disjoint_patch y.clear v
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ay,w.disj⟩),
    card_union_of_disjoint ax,count]

namespace Grow
variable {H : List Pt} {L R : List Panel} {s t : Seat} {a n : ℕ}

theorem sound_half (w : Bool)
    (g : HalfCredit H.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (tint s.2) (tint t.2) a)
    (leftSide : Board H s k n L) (r : DeepBoard H t l m R) (d : H.Nodup)
    (p : 1≤a+k+l) (e : H.length+n+m=Hex.Honey.H (a+k+l)) :
    SoundStock (a+k+l) (layouts w H L R) := by
  intro B u
  obtain ⟨x,i,y,j,_,v,rfl⟩ := in_layout.mp u
  have ab := apart_of_clear (leftSide.basic _ i).1 (r.basic _ j).1 v
  constructor
  · rw [List.toFinset_append,List.toFinset_append]
    exact g.fork (leftSide.fit _ i) (r.fit _ j) (leftSide.far i) (r.far j) ab p (by
      rw [List.toFinset_card_of_nodup d,leftSide.len i,r.len j,e])
  apply join_fresh (join_fresh d (leftSide.basic _ i).2.1 (leftSide.free i)) (r.basic _ j).2.1
  rw [List.toFinset_append]
  exact disjoint_union_left.mpr ⟨r.free j,ab.disj⟩

end Grow
end Hex.Honey
