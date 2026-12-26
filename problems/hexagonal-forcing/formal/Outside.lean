import Enclosing

/-! A direct geometric definition: every absent cell admits a walk of
absent cells escaping any prescribed finite set. Prove that this agrees
with the Euler condition on every nonempty connected collection. -/
namespace Hex.Honey
open Finset
variable {A L : Finset Pt} {p q : Pt}

inductive OutsideWalk (A : Finset Pt) (p : Pt) : Pt → Prop where
  | start (n : p ∉ A) : OutsideWalk A p p
  | step {q r} (h : OutsideWalk A p q) (e : Adj q r) (n : r ∉ A) :
      OutsideWalk A p r

def HoleFree (A : Finset Pt) : Prop :=
  ∀ p ∉ A, ∀ D : Finset Pt, ∃ q ∉ D, OutsideWalk A p q

theorem OutsideWalk.absent (w : OutsideWalk A p q) : q ∉ A := by
  cases w with
  | start n => exact n
  | step _ _ n => exact n

theorem Flat.holeFree (a : Flat A) : HoleFree A := by
  classical
  intro p n D
  by_contra! h
  let L := D.filter (OutsideWalk A p)
  have ok (q : Pt) (t : OutsideWalk A p q) : q ∈ L :=
    mem_filter.mpr ⟨by by_contra j;exact h q j t,t⟩
  have sub : rim L ⊆ edges A := by
    intro e m
    obtain ⟨x,u,i,j,rfl⟩ := mem_rim.mp m
    refine (mem_side_edges ..).mpr (.inr ?_)
    by_contra y
    exact j (ok _ (.step (mem_filter.mp u).2 ⟨i,rfl⟩ y))
  obtain ⟨v,m⟩ := some_vertex a.non
  have t : rim L ∈ net.cycles (verts A) (edges A) v :=
    Net.mem_cycles.mpr ⟨sub,fun w _ _ => even_rim _ w⟩
  obtain ⟨K,k,g⟩ := a.fill _ m t
  have eq : K=L := rim_injective g
  rw [eq] at k
  exact n (k (ok p (.start n)))

theorem HoleFree.inside (a : HoleFree A) (sub : rim L ⊆ edges A) : L ⊆ A := by
  intro p m
  by_contra n
  obtain ⟨q,far,w⟩ := a p n L
  have bound {x} (u : OutsideWalk A p x) : x ∈ L := by
    induction u with
    | start _ => exact m
    | step w e no ih =>
      obtain ⟨i,rfl⟩ := e
      by_contra out
      have y := (mem_side_edges ..).mp (sub (mem_rim.mpr ⟨_,ih,i,out,rfl⟩))
      exact y.elim w.absent no
  exact far (bound w)

theorem HoleFree.flat (a : HoleFree A) (n : A.Nonempty) (m : Meets A) : Flat A := by
  obtain ⟨D,b,t⟩ := enclosing n
  obtain ⟨v,h⟩ := some_vertex n
  refine ⟨n,m,((cellular m n).exact_iff h).mpr ?_⟩
  intro F f
  obtain ⟨L,_,e⟩ := t.fill _ (verts_mono b h) (Net.lift_cycle m.good (edges_mono b) f)
  exact ⟨L,a.inside (e.symm ▸ (Net.mem_cycles.mp f).1),e⟩

theorem flat_iff_holeFree : Flat A ↔ A.Nonempty ∧ Meets A ∧ HoleFree A :=
  ⟨fun h => ⟨h.non,h.linked,h.holeFree⟩,fun ⟨n,m,t⟩ => t.flat n m⟩

theorem no_holes_iff_euler (n : A.Nonempty) (m : Meets A) :
    HoleFree A ↔ A.card+(verts A).card=(edges A).card+1 :=
  ⟨fun h => (h.flat n m).euler,fun h => (show Flat A from ⟨n,m,h⟩).holeFree⟩
end Hex.Honey
