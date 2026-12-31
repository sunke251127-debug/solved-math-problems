import TurnCredit

/-! A conditional lower bound at any finite list of ports, in arbitrary colours. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}

abbrev Opening := Finset Pt × Bool

def rimOf : List Opening → Finset V
  | [] => ∅
  | p::ps => verts p.1 ∪ rimOf ps

noncomputable def tolls (f : State) : List Opening → ℕ
  | [] => 0
  | p::ps => toll (verts p.1) p.2 f + tolls f ps

structure PortReady (A : Finset Pt) (P : Patch) (p : Opening) : Prop where
  flat : Flat p.1
  sub : p.1 ⊆ A
  held : Held P (verts p.1)
  permit : Permits P (verts p.1) p.2

structure MultiCredit (A : Finset Pt) (L : List Opening) (k h : ℕ) : Prop where
  flat : Flat A
  size : A.card=h
  far : L.Pairwise (fun p q => Apart p.1 q.1)
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧
    (∀ p ∈ L, PortReady A P p) ∧
    ∀ f, Legal P f → HeldAt P (rimOf L) (k-tolls f L) f

variable {L : List Opening} {p : Opening} {h d : ℕ} {v : V}

theorem mem_port_rim : v ∈ rimOf L ↔ ∃ q ∈ L, v ∈ verts q.1 := by
  induction L with
  | nil => simp [rimOf]
  | cons q qs ih => simp [rimOf,ih]

theorem MultiCredit.attach (a : MultiCredit A (p::L) k h)
    (b : BranchCredit p.1 X p.2 n) (r : X.card=d)
    (away : Apart (A \ p.1) X) : MultiCredit (A ∪ X) L (k+n) (h+d) := by
  obtain ⟨P,l,f,w,cost⟩ := a.witness
  obtain ⟨Q,y,g,t,bound⟩ := b.witness
  obtain ⟨sep,pairs⟩ := List.pairwise_cons.mp a.far
  have u := w p List.mem_cons_self
  have meet := CommonDisk.meet u.flat u.sub away
  have join := meet.overlap_at l y f g u.held t
  have eq : A ∪ (p.1 ∪ X)=A ∪ X := by rw [← union_assoc,union_eq_left.mpr u.sub]
  have flat := meet.join a.flat b.flat
  have oe := overlay_cells (U:=verts p.1) l y
  rw [eq] at flat oe
  have next (q : Opening) (m : q ∈ L) : PortReady A P q := w _ (List.mem_cons_of_mem p m)
  have live (q : Opening) (m : q ∈ L) (v) (z : v ∈ verts q.1) : Live P.C v := by
    rw [l,← live_repr]
    exact verts_mono (next q m).sub z
  refine ⟨flat,?_,pairs,_,oe,join.perfect,?_,?_⟩
  · rw [card_union_of_disjoint (disjoint_patch b.clear away),a.size,r]
  · intro q m
    have v := next q m
    exact ⟨v.flat,v.sub.trans subset_union_left,
      join.hold_next v.held (live _ m) (sep q m).vertices,
      join.permit_next v.permit (live _ m) (sep q m).vertices⟩
  intro f e W small
  obtain ⟨l₁,l₂⟩ := join.legal.mp e
  have u₀ := cost f l₁
  rw [rimOf,tolls] at u₀
  refine join.add_at e u.permit u₀ (bound f l₂) ?_ ?_ W (by omega)
  · intro v m
    obtain ⟨q,s,z⟩ := mem_port_rim.mp m
    exact live _ s v z
  rw [disjoint_left]
  intro v m z
  obtain ⟨q,s,x⟩ := mem_port_rim.mp z
  exact disjoint_left.mp (sep q s).vertices m x

theorem MultiCredit.close (a : MultiCredit A [] k h) (p : 1≤k)
    (c : h=H k) : Optimal A k := by
  obtain ⟨P,l,f,_,cost⟩ := a.witness
  refine needed_optimum p (a.size.trans c) a.flat l f ?_
  intro g t S small
  obtain ⟨v,w,z,d,_⟩ := cost g t S (by simpa [tolls] using small)
  exact ⟨v,w,z,d⟩

theorem Apart.lift_sdiff (a : Apart (A \ S) X) (s : Apart Y X) :
    Apart ((A ∪ Y) \ S) X := by
  apply (a.symm.add s.symm).symm.sub
  intro i t
  obtain ⟨b,n⟩ := mem_sdiff.mp t
  exact mem_union.mpr ((mem_union.mp b).imp_left fun v => mem_sdiff.mpr ⟨v,n⟩)

end Hex.Honey
