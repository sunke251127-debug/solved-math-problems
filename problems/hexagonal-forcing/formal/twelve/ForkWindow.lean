import ForkPriceCore

/-! Both leaf attachments preserve the surjective restriction to the original 22-cell patch. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T U W X Y : Finset Pt} {P Q R : Patch} {b c d : Bool}


theorem Stem12.restrict (s : Stem12 B A S T b c) (x : Limb S X b 3)
    (y : Limb T Y c 3) (u : Apart (A \ S) X) (v : Apart (A \ T) Y)
    (w : Apart X Y) (L : SolidOn B S) (J : SolidOn B T) :
    ∃ P Q : Patch, P.C=areaOf B ∧ Perfect P ∧ Q.C=areaOf (A ∪ X ∪ Y) ∧ Perfect Q ∧
      StateWindow P Q := by
  have a := s.central
  obtain ⟨I,P,i,im,p,pf,m,h1,h2⟩ := s.opens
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
  refine ⟨I,_,i,im,endp,b2.perfect,m.trans ((b1.window ?_).trans (b2.window ?_))⟩
  · exact fun f h => L.obtain i im f (m.read f h)
  exact fun f h => J.obtain i im f (m.read f (b1.legal.mp h).1)


theorem Apart.after_union (h : Apart (A \ S) X) (b : Apart W X) :
    Apart ((A ∪ W) \ S) X := by
  apply (h.symm.add b.symm).symm.sub
  intro i m
  obtain ⟨e,d⟩ := mem_sdiff.mp m
  exact mem_union.mpr ((mem_union.mp e).imp_left fun u => mem_sdiff.mpr ⟨u,d⟩)

theorem ForkPriceCore.real (a : ForkPriceCore A S T U b c d)
    (w : BranchCredit S W b 4) (x : Limb T X c 3) (y : Limb U Y d 3)
    (r : Apart (A \ S) W) (h : Apart (A \ T) X) (v : Apart (A \ U) Y)
    (l : Apart W X) (k : Apart W Y) (t : Apart X Y)
    (I : SolidOn A S) (L : SolidOn A T) (J : SolidOn A U)
    (o : Optimal A 3) (n : W.card=35) (e : X.card=22) (f : Y.card=22) :
    Optimal (A ∪ W ∪ X ∪ Y) 12 ∧ ∃ P Q : Patch, P.C=areaOf A ∧ Perfect P ∧
      Q.C=areaOf (A ∪ W ∪ X ∪ Y) ∧ Perfect Q ∧ StateWindow P Q := by
  have z := a.first w r I
  have u := h.after_union l
  have g := v.after_union k
  refine ⟨z.central.fork x y u g t (by decide) ?_,z.restrict x y u g t L J⟩
  rw [card_union_of_disjoint (disjoint_patch w.clear r),o.2.2.2,n,e,f,formula,formula]
  decide

end Hex.Honey
