import CellWidth
import CoreProjection

/-! Only the largest component of the enclosed cells is needed. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

namespace RimParts
variable {f : Seg → Finset Pt} (a : RimParts A B T f)

def site : V ⊕ Seg → V
  | .inl w => w
  | .inr b => net.left b

include a

theorem internal (h : e ∈ edges A \ T) (n : e ∉ B) : f e ⊆ enclosed A A := by
  obtain ⟨s,_,r⟩ := a.all_parts _ h
  intro p m
  refine in_enclosed.mpr ⟨s m,?_⟩
  by_contra no
  obtain ⟨d,b,t⟩ := a.picked.meets _ (s m) no
  obtain ⟨i,rfl⟩ := mem_sides.mp t
  have miss : p+dir i ∉ A := ((side_rim ..).mp (a.picked.border b)).elim
    (fun z => z.2) (fun z => (z.2 (s m)).elim)
  have d : side p i ∈ rim (f e) := (side_rim ..).mpr (.inl ⟨m,mt (@s _) miss⟩)
  rcases mem_insert.mp (r d) with eq|mt
  · exact n (eq ▸ b)
  exact (mem_sdiff.mp (a.sub mt)).2 b

theorem location (y : V ⊕ Seg) (h : e ∈ net.loadAt (edges A) T (pathSet f) y \ B) :
    site y ∈ verts (f e) ∧ f e ⊆ enclosed A A := by
  obtain ⟨m,n⟩ := mem_sdiff.mp h
  obtain ⟨w,c⟩ := mem_filter.mp m
  refine ⟨?_,a.internal w n⟩
  cases y with
  | inl x =>
    obtain ⟨t,p,r⟩ := c
    exact (v_iff ..).mpr ⟨t,rim_sub _ p,r⟩
  | inr t => exact (edges_ends (rim_sub _ c)).1

theorem local_projection (y : V ⊕ Seg) (z : Zone (enclosed A A)) (k : site y ∈ verts z.val) :
    (net.loadAt (edges A) T (pathSet f) y \ B).card ≤ z.val.card := by
  apply projected_rank T
  intro e m
  obtain ⟨u,s⟩ := a.location _ m
  have w := (mem_filter.mp (mem_sdiff.mp m).1).1
  obtain ⟨_,_,r⟩ := a.all_parts _ w
  have l : rim (f e ∩ z.val) ⊆ insert e T := (restrict_rim z s).trans r
  have g : e ∈ rim (f e ∩ z.val) := by
    by_contra n
    have b : rim (f e ∩ z.val) ⊆ T :=
      fun _ t => (mem_insert.mp (l t)).resolve_left (fun h => n (h ▸ t))
    obtain ⟨x,h⟩ := some_vertex a.flat.non
    have q := a.tree.tree_trivial a.eq h (Net.mem_cycles.mpr ⟨b,fun v _ _ => even_rim _ v⟩)
    exact (rim_nonempty (zone_hit z s u k)).ne_empty q
  refine ⟨f e ∩ z.val,inter_subset_right,?_⟩
  ext d
  exact mem_sdiff.trans (Iff.trans
    (show d ∈ rim (f e ∩ z.val) ∧ d ∉ T ↔ d=e from
      ⟨fun b => (mem_insert.mp (l b.1)).resolve_right b.2,
       fun h => h.symm ▸ And.intro g (mem_sdiff.mp w).2⟩) mem_singleton.symm)

end RimParts

theorem Flat.cluster_width {n : ℕ} (a : Flat A) (b : ∀ z : Zone (enclosed A A), z.val.card ≤ n) :
    treewidth A ≤ 3+n := by
  obtain ⟨B,T,f,r⟩ := a.parts
  apply r.local_bound
  intro y
  rcases (net.loadAt (edges A) T (RimParts.pathSet f) y \ B).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨e,t⟩ := h
  obtain ⟨l,s⟩ := r.location y t
  obtain ⟨p,m,c⟩ := mem_verts.mp l
  obtain ⟨z,w⟩ := zone_here (s m)
  exact (r.local_projection y z (mem_verts.mpr ⟨p,w,c⟩)).trans (b _)

theorem Flat.isolated_width (a : Flat A)
    (b : ∀ p ∈ enclosed A A, ∀ q ∈ enclosed A A, ¬Adj p q) : treewidth A ≤ 4 := by
  apply a.cluster_width (n:=1)
  intro z
  apply card_le_one.mpr
  intro p m q t
  by_contra ne
  obtain ⟨u,l,h⟩ := ((regions _).link z).contact m t ne
  exact b p (zone_sub z m) u (zone_sub z l) h

end Hex.Honey
