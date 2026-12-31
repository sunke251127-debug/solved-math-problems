import PivotChange
import NonaAnchor
import PortQueue

/-! Gluing a branch across a disjoint opening leaves the marked six-cell block available for recognition on the final graph. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

variable {S X : Finset Pt} {b : Bool} {p : Opening} {L : List Opening} {n h l : ℕ}

theorem SupportedPivot.far (v : SupportedPivot A S b k)
    (e : MultiCredit A (p::L) n h) (r : BranchCredit p.1 X p.2 l)
    (d : Apart p.1 S) (a : Apart (A \ p.1) X) : SupportedPivot (A ∪ X) S b 0 := by
  obtain ⟨T,z,w⟩ := v.witness
  obtain ⟨P,y,c,o,_⟩ := e.witness
  have f := w.rematch v.flat z y c
  have u := o p List.mem_cons_self
  obtain ⟨Q,q,g,t,_⟩ := r.witness
  have meet := CommonDisk.meet u.flat u.sub a
  have j := meet.overlap_at y q c g u.held t
  have eq : A ∪ (p.1 ∪ X)=A ∪ X := by rw [← union_assoc,union_eq_left.mpr u.sub]
  refine ⟨eq ▸ meet.join v.flat r.flat,v.sub.trans subset_union_left,
    overlay P Q (verts p.1),by rw [overlay_cells y q,eq],j.perfect,?_,?_,?_,?_⟩
  · exact fun i m => live_union.mpr (.inl (f.live i m))
  · exact fun b a => f.same b (j.legal.mp a).1
  · exact j.permit_next f.reset f.live d.vertices
  exact fun _ _ _ n => False.elim (Nat.not_lt_zero _ n)

theorem SupportedPivot.recognize (v : SupportedPivot A S true n)
    (a : Optimal A k) (b : 3≤k) (c : S.card=6) : HasTriple A := by
  obtain ⟨⟨P,M⟩,e,f⟩ := v.witness
  change P=areaOf A at e
  subst P
  let D : World := ⟨A,M,v.flat,f.perfect⟩
  obtain ⟨t,m,_⟩ := World.pivot_triple (D:=D) a b v.sub c f
  exact ⟨D,rfl,t,m⟩

end Hex.Honey
