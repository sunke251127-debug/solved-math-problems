import TurnCredit

/-! Attach a branch at any one of three quiet terminals. The two
others keep their one-unit correction, so the two-socket lemma applies. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}

structure ThreeCredit (A S T U : Finset Pt) (k : ℕ) : Prop where
  flat : Flat A
  one : Flat S
  two : Flat T
  three : Flat U
  sub1 : S ⊆ A
  sub2 : T ⊆ A
  sub3 : U ⊆ A
  st : Apart S T
  su : Apart S U
  tu : Apart T U
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧
    Held P (verts S) ∧ Held P (verts T) ∧ Held P (verts U) ∧
    Permits P (verts S) true ∧ Permits P (verts T) true ∧ Permits P (verts U) true ∧
    ∀ f, Legal P f → HeldAt P (verts S ∪ (verts T ∪ verts U))
      (k-toll (verts S) true f-toll (verts T) true f-toll (verts U) true f) f

theorem ThreeCredit.first (a : ThreeCredit A S T U k) (x : BranchCredit S X true n)
    (sep : Apart (A \ S) X) : Credit (A ∪ X) T U true true (k+n) := by
  obtain ⟨P,p,pf,h1,h2,h3,z1,z2,z3,cost⟩ := a.witness
  obtain ⟨Q,q,qf,s1,c1⟩ := x.witness
  have meet := CommonDisk.meet a.one a.sub1 sep
  have eq : A ∪ (S ∪ X)=A ∪ X := by rw [← union_assoc,union_eq_left.mpr a.sub1]
  have flat := meet.join a.flat x.flat
  rw [eq] at flat
  have b := meet.overlap_at p q pf qf h1 s1
  have aux {V' : Finset Pt} (e : V' ⊆ A) (v) (m : v ∈ verts V') : Live P.C v := by
    rw [p,← live_repr]
    exact verts_mono e m
  have oe := overlay_cells (U:=verts S) p q
  rw [eq] at oe
  refine ⟨flat,a.two,a.three,a.sub2.trans subset_union_left,a.sub3.trans subset_union_left,
    a.tu,_,oe,b.perfect,b.hold_next h2 (aux a.sub2) a.st.vertices,
    b.hold_next h3 (aux a.sub3) a.su.vertices,b.permit_next z2 (aux a.sub2) a.st.vertices,
    b.permit_next z3 (aux a.sub3) a.su.vertices,?_⟩
  intro f h W small
  obtain ⟨u,v⟩ := b.legal.mp h
  refine b.add_at h z1 (cost f u) (c1 f v) ?_
    (disjoint_union_right.mpr ⟨a.st.vertices,a.su.vertices⟩) W (by omega)
  intro y m
  exact (mem_union.mp m).elim (aux a.sub2 y) (aux a.sub3 y)

theorem ThreeCredit.fork (a : ThreeCredit A S T U k) (x : BranchCredit S X true n)
    (y : BranchCredit T Y true n) (z : BranchCredit U Z true n)
    (sx : Apart (A \ S) X) (ty : Apart (A \ T) Y) (uz : Apart (A \ U) Z)
    (xy : Apart X Y) (xz : Apart X Z) (yz : Apart Y Z)
    (pos : 1≤k+n+n+n) (count : A.card+X.card+Y.card+Z.card=H (k+n+n+n)) :
    Optimal (A ∪ X ∪ Y ∪ Z) (k+n+n+n) := by
  have far {D R : Finset Pt} (d : Apart (A \ D) R) (e : Apart X R) :
      Apart ((A ∪ X) \ D) R := by
    apply (d.symm.add e.symm).symm.sub
    intro t u
    obtain ⟨p,q⟩ := mem_sdiff.mp u
    exact mem_union.mpr ((mem_union.mp p).imp_left (fun m => mem_sdiff.mpr ⟨m,q⟩))
  apply (a.first x sx).fork y z (far ty xy) (far uz xz) yz pos
  rwa [card_union_of_disjoint (disjoint_patch x.clear sx)]

end Hex.Honey
