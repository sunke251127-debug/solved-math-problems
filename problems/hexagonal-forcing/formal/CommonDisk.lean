import Detach
import EndForce

/-! Glue two disks along a smaller disk without additional contacts.
The two pieces may overlap in more than one face. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A D S T X Y : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool}

theorem Apart.vertices (a : Apart A D) : Disjoint (verts A) (verts D) := by
  apply disjoint_left.mpr
  intro v m n
  obtain ⟨p,h,w⟩ := mem_verts.mp m
  obtain ⟨q,r,g⟩ := mem_verts.mp n
  exact a _ h _ r (share_corner w g)

structure CommonDisk (A D S : Finset Pt) : Prop where
  flat : Flat S
  cells : A ∩ D=S
  points : verts A ∩ verts D=verts S
  sides : edges A ∩ edges D=edges S

namespace CommonDisk

theorem left (a : CommonDisk A D S) : S ⊆ A := a.cells ▸ inter_subset_left
theorem right (a : CommonDisk A D S) : S ⊆ D := a.cells ▸ inter_subset_right

theorem join (a : CommonDisk A D S) (p : Flat A) (q : Flat D) : Flat (A ∪ D) := by
  obtain ⟨x,h⟩ := a.flat.non
  have connected : Meets (A ∪ D) := by
    intro U r y m w z n
    have lp := p.linked U (fun _ g _ t => r _ (mem_union_left _ g) _ (mem_union_left _ t))
    have lq := q.linked U (fun _ g _ t => r _ (mem_union_right _ g) _ (mem_union_right _ t))
    have s := (mem_union.mp m).elim (fun b => lp y b w x (a.left h)) (fun b => lq y b w x (a.right h))
    exact (mem_union.mp n).elim (lp x (a.left h) s z) (lq x (a.right h) s z)
  refine ⟨p.non.mono subset_union_left,connected,?_⟩
  have e := card_union_add_card_inter A D
  have f := card_union_add_card_inter (verts A) (verts D)
  have g := card_union_add_card_inter (edges A) (edges D)
  rw [a.cells] at e
  rw [a.points] at f
  rw [a.sides] at g
  rw [verts_union,edges_union]
  have := p.euler
  have := q.euler
  have := a.flat.euler
  omega

theorem insert_right {α : Type} [DecidableEq α] {L M N : Finset α} (s : N ⊆ L)
    (d : Disjoint (L \ N) M) : L ∩ (N ∪ M)=N := by
  ext x
  simp only [mem_inter,mem_union]
  refine ⟨fun ⟨l,h⟩ => ?_,fun n => ⟨s n,.inl n⟩⟩
  rcases h with h|h
  · exact h
  exact Classical.byContradiction (fun t => disjoint_left.mp d (mem_sdiff.mpr ⟨l,t⟩) h)

theorem meet (w : Flat S) (s : S ⊆ A) (b : Apart (A \ S) X) :
    CommonDisk A (S ∪ X) S := by
  have hv : verts A \ verts S ⊆ verts (A \ S) := by
    intro v m
    obtain ⟨i,h,p⟩ := mem_verts.mp (mem_sdiff.mp m).1
    exact mem_verts.mpr ⟨i,mem_sdiff.mpr ⟨h,fun n => (mem_sdiff.mp m).2
      (mem_verts.mpr ⟨_,n,p⟩)⟩,p⟩
  have he : edges A \ edges S ⊆ edges (A \ S) := by
    intro v m
    obtain ⟨i,h,p⟩ := mem_edges.mp (mem_sdiff.mp m).1
    exact mem_edges.mpr ⟨i,mem_sdiff.mpr ⟨h,fun n => (mem_sdiff.mp m).2
      (mem_edges.mpr ⟨_,n,p⟩)⟩,p⟩
  refine ⟨w,insert_right s b.disj,?_,?_⟩
  · rw [verts_union]
    exact insert_right (verts_mono s) (b.vertices.mono_left hv)
  rw [edges_union]
  exact insert_right (edges_mono s) ((apart_edges b.vertices).mono_left he)

theorem plus_left {α : Type} [DecidableEq α] {L M N : Finset α}
    (d : Disjoint M N) : (L ∪ M) ∩ N=L ∩ N := by
  ext x
  simp only [mem_inter,mem_union]
  exact ⟨fun ⟨h,t⟩ => ⟨h.resolve_right (fun e => disjoint_left.mp d e t),t⟩,
    fun ⟨h,t⟩ => ⟨.inl h,t⟩⟩

theorem extend (a : CommonDisk A D S) (d : Apart X D) : CommonDisk (A ∪ X) D S := by
  refine ⟨a.flat,(plus_left d.disj).trans a.cells,?_,?_⟩
  · rw [verts_union,plus_left d.vertices,a.points]
  rw [edges_union,plus_left (apart_edges d.vertices),a.sides]

end CommonDisk
end Hex.Honey
