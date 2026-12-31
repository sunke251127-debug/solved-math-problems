import StarTrace

/-! Gluing preserves all spokes, old terminal witnesses and the still open sockets. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Grow
variable {A B S X Y Z : Finset Pt} {b c : Bool} {k l : ℕ}
  {P Q : Patch} {p : Pt} {U W : Finset V} {s t : Seat} {M R : Finset Seat}

theorem AttachedPort.next (x : AttachedPort P M t) (a : OverlapAt P Q (verts (portCells s)))
    (e : P.C=areaOf A) (i : s ∈ M) (d : s≠t) :
    AttachedPort (overlay P Q (verts (portCells s))) M t := by
  obtain ⟨Y,h,w,z⟩ := x
  exact ⟨Y,h,a.extend_side e w (z _ i d),z⟩

theorem StarTrace.glue (z : StarTrace P M (insert s R) p)
    (a : OverlapAt P Q (verts (portCells s)))
    (e : P.C=areaOf A) (y : WideSocket Q (portCells s) (tint s.2))
    (g : PortSet M B) (h : B ⊆ A) (r : insert s R ⊆ M) (m : s ∉ R)
    (u : Q.C=areaOf (portCells s ∪ X)) :
    StarTrace (overlay P Q (verts (portCells s))) M R p := by
  have i := r (mem_insert_self _ _)
  have b := z.free s (mem_insert_self _ _)
  have d {t} (j : t ∈ M) (n : t≠s) := (g.far s i t j n.symm).vertices
  refine ⟨a.extend_varies e b.same z.active,fun t l => a.extend_spoke e b.same (z.near _ l),
    ?_,?_⟩
  · intro t l
    have j := r (mem_insert_of_mem l)
    exact (z.free t (mem_insert_of_mem l)).next a (g.live h e j)
      (d j (fun w => m (w ▸ l)))
  intro t j l
  by_cases n : t=s
  · subst t
    obtain ⟨Y,f,w⟩ := y
    refine ⟨Y,f,a.incoming b.reset u (verts_mono f) w,?_⟩
    intro v q k
    apply disjoint_left.mpr
    intro x t p
    apply a.outside (g.live h e q) (d q k) t
    rw [u,← live_repr]
    exact verts_mono (show Y ⊆ portCells s ∪ X from fun i r => by
      have := w.sub i r;rwa [u] at this) p
  exact (z.done t j (by simp [n,l])).next a e i (Ne.symm n)

theorem StarStage.attach (z : StarStage B A M (insert s R) p k) (m : s ∉ R)
    (arm : WideLimb (portCells s) X (tint s.2) l) (v : Apart (A \ portCells s) X) :
    StarStage B (A ∪ X) M R p (k+l) := by
  obtain ⟨P,e,n,t,c⟩ := z.witness
  obtain ⟨Q,u,w,b,y⟩ := arm.1.witness
  have i := z.pending (mem_insert_self _ _)
  have r : R ⊆ M := (subset_insert _ _).trans z.pending
  have f := (z.part.sub _ i).trans z.sub
  have j := CommonDisk.meet (z.part.disk s i) f v
  have a := j.overlap_at e u n w (t.free s (mem_insert_self _ _)).reset.keeps b
  have eq : A ∪ (portCells s ∪ X)=A ∪ X := by rw [← union_assoc,union_eq_left.mpr f]
  have l := j.join z.flat arm.1.flat
  rw [eq] at l
  refine ⟨z.part,z.sub.trans subset_union_left,r,l,_,?_,a.perfect,
    t.glue a e (arm.2 _ u w) z.part z.sub z.pending m u,?_⟩
  · rw [overlay_cells e u,eq]
  have d : portUnion (insert s R)=verts (portCells s) ∪ portUnion R := by
    rw [portUnion,biUnion_insert,portUnion]
  rw [d] at c
  exact a.add (t.free s (mem_insert_self _ _)).reset c y (z.part.lives z.sub e r)
    (z.part.dis i r m)

end Hex.Honey
