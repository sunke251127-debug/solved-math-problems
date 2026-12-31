import StateWindow
import LongBoard

/-! Uniformity in the centre is independent of the chosen perfect matching. A two-port construction gives a window onto this centre. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T X Y : Finset Pt} {b c : Bool} {k l m : ℕ}
  {P Q R : Patch} {U W : Finset V}


def SolidOn (A S : Finset Pt) :=
  ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧ UniformOn P (verts S)

theorem SolidOn.obtain (a : SolidOn A S) (q : Q.C=areaOf A) (n : Perfect Q) :
    UniformOn Q (verts S) := by
  obtain ⟨⟨p,M⟩,h,m,w⟩ := a
  rcases Q with ⟨r,N⟩
  change r=areaOf A at q
  change p=areaOf A at h
  subst p r
  intro f u
  obtain ⟨Z,d,e⟩ := finite_write n u
  have g := finite_read m d
  apply w f
  apply g.eqOn m
  intro v t
  exact (e v ((live_repr _ _).mpr t)).symm

theorem Credit.open_pair (a : Credit A S T b c k) (x : BranchCredit S X b l)
    (y : BranchCredit T Y c m) (u : Apart (A \ S) X) (v : Apart (A \ T) Y)
    (w : Apart X Y) (L : SolidOn A S) (J : SolidOn A T) :
    ∃ P Q : Patch, P.C=areaOf A ∧ Perfect P ∧ Q.C=areaOf (A ∪ X ∪ Y) ∧ Perfect Q ∧
      StateWindow P Q := by
  obtain ⟨P,p,pf,h1,h2,_⟩ := a.witness
  obtain ⟨Q,q,qf,s1,_⟩ := x.witness
  obtain ⟨R,r,rf,s2,_⟩ := y.witness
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
  refine ⟨P,_,p,pf,endp,b2.perfect,(b1.window (L.obtain p pf)).trans (b2.window ?_)⟩
  exact fun f h => J.obtain p pf f (b1.legal.mp h).1

end Hex.Honey
