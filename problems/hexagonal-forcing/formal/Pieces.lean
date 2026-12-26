import FaceEdges
namespace Hex.Honey
open Finset
variable {A D : Finset Pt} {v : V} {p q : Pt}

theorem Adj.common (a : Adj p q) : ∃ v, v ∈ corners p ∧ v ∈ corners q := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨_,has_corner p i,(corner_cell ..).mpr (.inr (.inl rfl))⟩

theorem unequal_to_near (d : Disjoint A D) (m : v ∈ verts A) (t : v ∈ verts D) :
    0 < segs A D := by
  obtain ⟨a,k,z⟩ := mem_verts.mp m
  obtain ⟨b,w,g⟩ := mem_verts.mp t
  exact (adjacent_segs d).mpr ⟨a,k,b,w,
    (share_corner z g).resolve_left (fun e => disjoint_left.mp d k (e.symm ▸ w))⟩

theorem apart_cells (d : Disjoint (verts A) (verts D)) : Disjoint A D :=
  disjoint_left.mpr fun _ m t => disjoint_left.mp d (has_vertex m 0) (has_vertex t 0)
theorem apart_edges (d : Disjoint (verts A) (verts D)) : Disjoint (edges A) (edges D) :=
  disjoint_left.mpr fun _ m t => disjoint_left.mp d (edges_ends m).1 (edges_ends t).1

theorem no_join (d : Disjoint A D) (n : ¬ 0 < segs A D) :
    joinN A D=0 := by
  have k : Disjoint (verts A) (verts D) := disjoint_left.mpr
    (fun _ a b => n (unequal_to_near d a b))
  rw [joinN,tips,disjoint_iff_inter_eq_empty.mp k,card_empty,zero_tsub]

structure Pieces (X : Type) where
  set : X → Finset Pt
  non : ∀ x, (set x).Nonempty
  link : ∀ x, Meets (set x)
  sep : ∀ {x y}, x ≠ y → Disjoint (verts (set x)) (verts (set y))

namespace Pieces
variable {X : Type} (P : Pieces X) {x y : X} {S : Finset X}
def merge (S : Finset X) := S.biUnion P.set
abbrev all [Fintype X] := P.merge univ
theorem mem : p ∈ P.merge S ↔ ∃ i ∈ S, p ∈ P.set i := mem_biUnion
theorem subset (a : x ∈ S) : P.set x ⊆ P.merge S := fun _ m => P.mem.mpr ⟨x,a,m⟩
theorem suball [Fintype X] (x : X) : P.set x ⊆ P.all := P.subset (mem_univ _)
theorem merge_sub [Fintype X] (S : Finset X) : P.merge S ⊆ P.all := by
  intro p m
  obtain ⟨i,_,u⟩ := P.mem.mp m
  exact P.suball _ u
theorem at_all [Fintype X] : p ∈ P.all ↔ ∃ i, p ∈ P.set i := by simp [P.mem]
theorem unique (m : v ∈ verts (P.set x)) (n : v ∈ verts (P.set y)) : x=y :=
  by_contra fun z => disjoint_left.mp (P.sep z) m n
theorem unique_cell (m : p ∈ P.set x) (n : p ∈ P.set y) : x=y :=
  P.unique (has_vertex m 0) (has_vertex n 0)
theorem unique_adj (m : p ∈ P.set x) (n : q ∈ P.set y) (h : Adj p q) : x=y := by
  obtain ⟨v,u,w⟩ := h.common
  exact P.unique (mem_verts.mpr ⟨p,m,u⟩) (mem_verts.mpr ⟨q,n,w⟩)

theorem mergeV (S : Finset X) :
    verts (P.merge S)=S.biUnion (fun x => verts (P.set x)) := by
  ext v
  simp only [mem_verts,P.mem,mem_biUnion]
  grind
theorem mergeE (S : Finset X) :
    edges (P.merge S)=S.biUnion (fun x => edges (P.set x)) := by
  ext e
  simp only [mem_edges,P.mem,mem_biUnion]
  grind

theorem card (S : Finset X) : (P.merge S).card = ∑ i ∈ S, (P.set i).card :=
  card_biUnion fun _ _ _ _ n => apart_cells (P.sep n)

theorem euler (S : Finset X) : chi (P.merge S) = ∑ i ∈ S, chi (P.set i) := by
  simp only [chi,P.card,P.mergeV,P.mergeE,
    card_biUnion (s:=S) (t:=fun i => verts (P.set i)) (fun _ _ _ _ n => P.sep n),
    card_biUnion (s:=S) (t:=fun i => edges (P.set i)) (fun _ _ _ _ n => apart_edges (P.sep n)),
    Nat.cast_sum,sum_add_distrib,sum_sub_distrib]

theorem vertex_card (W : Finset V) (S : Finset X) :
    (W ∩ verts (P.merge S)).card = ∑ i ∈ S, (W ∩ verts (P.set i)).card := by
  rw [P.mergeV,inter_biUnion]
  exact card_biUnion fun _ _ _ _ n => (P.sep n).mono inter_subset_right inter_subset_right

theorem shared_card (A : Finset Pt) (S : Finset X) :
    segs A (P.merge S)=∑ i ∈ S, segs A (P.set i) := by
  unfold segs
  rw [P.mergeE,inter_biUnion]
  exact card_biUnion fun _ _ _ _ n => (apart_edges (P.sep n)).mono inter_subset_right inter_subset_right

theorem boundary_card (A : Finset Pt) (S : Finset X) :
    along A (P.merge S)=∑ i ∈ S, along A (P.set i) := P.vertex_card _ _

theorem joined (d : Disjoint A (P.merge S)) :
    joinN A (P.merge S)=∑ i ∈ S, joinN A (P.set i) := by
  have t := sum_congr (s₁:=S) rfl
    (fun _ m => tips_formula (d.mono_right (P.subset m)))
  rw [sum_add_distrib,← P.shared_card] at t
  have a : tips A (P.merge S)=∑ i ∈ S, tips A (P.set i) := P.vertex_card ..
  rw [← a,tips_formula d] at t
  exact Nat.add_left_cancel t

theorem repeats (d : Disjoint A (P.merge S)) :
    twice A (P.merge S)=∑ i ∈ S, twice A (P.set i) := by
  have t := sum_congr (s₁:=S) rfl (fun _ m => along_formula (d.mono_right (P.subset m)))
  rw [sum_add_distrib,← mul_sum,← P.joined d,← P.boundary_card,along_formula d] at t
  exact Nat.add_right_cancel t

theorem stays (a : Meets A) (h : ∀ i ∈ S, ∃ p ∈ A, ∃ q ∈ P.set i, Adj p q) :
    Meets (A ∪ P.merge S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [merge] using a
  | @insert i S n ih =>
    obtain ⟨p,m,q,t,g⟩ := h i (mem_insert_self ..)
    have z := ih (fun _ b => h _ (mem_insert_of_mem b))
    have eq : P.merge (insert i S)=P.merge S ∪ P.set i := by
      simp [merge,biUnion_insert,union_comm]
    rw [eq,← union_assoc]
    exact z.union (P.link i) (mem_union_left _ m) t g
end Pieces
end Hex.Honey
