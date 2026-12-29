import LongCapacity

/-! Two independent wings give four interface cases. The last has no
legal state in the central tile. We require no injectivity of the gluing book. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
variable {A D S T X Y : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V} {F G : State → Prop}

theorem BaseCap.bound (a : Credit A S T b c k) (x : BranchCredit S X b l) (y : BranchCredit T Y c m)
    (u : Apart (A \ S) X) (v : Apart (A \ T) Y) (w : Apart X Y)
    (z : BaseCap A S T b c k) (s : LongCap S X b l) (t : LongCap T Y c m) :
    (maxima (A ∪ X ∪ Y)).card ≤ 5452*2^(k+l+m) := by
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
  have qq := (((z.qq p pf).join (s.quiet q qf) b1).join (t.quiet r rf) b2)
  have ql := (((z.ql p pf).join (s.quiet q qf) b1).join (t.loud r rf) b2)
  have lq := (((z.lq p pf).join (s.loud q qf) b1).join (t.quiet r rf) b2)
  have ll := (((z.ll p pf).join (s.loud q qf) b1).join (t.loud r rf) b2)
  have all := (qq.either ql).either (lq.either ll)
  apply Nat.le_trans (all.complete ?_ endp b2.perfect)
  · rw [pow_add,pow_add]
    exact le_of_eq (by ring)
  intro f h
  obtain ⟨e,g⟩ := b2.legal.mp h
  rcases s1.solid (b1.legal.mp e).2 b with h|h <;> rcases s2.solid g c with i|i
  · exact .inl (.inl ⟨⟨⟨h,i⟩,h⟩,i⟩)
  · exact .inl (.inr ⟨⟨⟨h,i⟩,h⟩,i⟩)
  · exact .inr (.inl ⟨⟨⟨h,i⟩,h⟩,i⟩)
  exact .inr (.inr ⟨⟨⟨h,i⟩,h⟩,i⟩)

end Hex.Honey
