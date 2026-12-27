import RimParts

/-! The sharp treewidth bound needed at the first two areas. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

theorem a_width (A : Finset Pt) : ∃ n, net.HasWidth (verts A) (edges A) n :=
  Net.exists_width (fun _ h => edges_ends h)

noncomputable def treewidth (A : Finset Pt) : ℕ := Nat.find (a_width A)

theorem has_treewidth (A : Finset Pt) :
    net.HasWidth (verts A) (edges A) (treewidth A) := Nat.find_spec (a_width A)

theorem width_le {n} : treewidth A ≤ n ↔ net.HasWidth (verts A) (edges A) n :=
  ⟨fun h => (has_treewidth A).mono h,Nat.find_min' (a_width A)⟩

theorem width_mono (h : S ⊆ A) : treewidth S ≤ treewidth A := by
  obtain ⟨D,w⟩ := has_treewidth A
  let F : net.Decomposition (verts S) (edges S) := {
    Node := D.Node, Link := D.Link
    tree := D.tree, nodes := D.nodes, links := D.links
    good := D.good, acyclic := D.acyclic
    bag := fun u => D.bag u ∩ verts S
    sub := fun _ _ => inter_subset_right
    cover := by
      intro v b
      obtain ⟨i,m,k⟩ := D.cover _ (verts_mono h b)
      exact ⟨i,m,mem_inter.mpr ⟨k,b⟩⟩
    edges := by
      intro e b
      obtain ⟨i,m,l,r⟩ := D.edges _ (edges_mono h b)
      exact ⟨i,m,mem_inter.mpr ⟨l,(edges_ends b).1⟩,mem_inter.mpr ⟨r,(edges_ends b).2⟩⟩
    running := by
      intro v b
      simpa only [mem_inter,b,and_true] using D.running _ (verts_mono h b)
  }
  exact width_le.mpr ⟨F,fun i hi => (card_le_card inter_subset_left).trans (w i hi)⟩

namespace RimParts
variable {f : Seg → Finset Pt} (a : RimParts A B T f)
include a

theorem congestion {n : ℕ} (r : ∀ y, (net.loadAt (edges A) T (pathSet f) y \ B).card ≤ n)
    (u : V ⊕ Seg) (C : Finset Pt)
    (touch : ∀ e ∈ B, net.uses (rim (f e)) u → ∃ p ∈ f e, p ∈ C) :
    (net.loadAt (edges A) T (pathSet f) u).card ≤ C.card + n := by
  let L := net.loadAt (edges A) T (pathSet f) u
  have z (x : ↥(L ∩ B)) : ∃ p : ↥C, p.val ∈ f x.val := by
    obtain ⟨m,b⟩ := mem_inter.mp x.property
    have h := (mem_filter.mp m).2
    obtain ⟨p,d,w⟩ := touch _ b h
    exact ⟨⟨p,w⟩,d⟩
  choose j hj using z
  have inj : Function.Injective j := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have d := a.disjoint (mem_inter.mp x.property).2 (mem_inter.mp y.property).2 ne
    exact disjoint_left.mp d (hj x) (by rw [eq]; exact hj y)
  have i : (L ∩ B).card ≤ C.card := by simpa using Fintype.card_le_of_injective j inj
  have k : (L \ B).card ≤ n := r _
  change L.card ≤ _
  have := card_sdiff_add_card_inter L B
  omega

theorem small : treewidth A ≤ A.card+1 := by
  have b (u : V ⊕ Seg) : (net.loadAt (edges A) T (pathSet f) u).card ≤ A.card :=
    (card_le_card (filter_subset ..)).trans a.count.1.le
  exact width_le.mpr (Net.route_width a.flat.linked.good a.tree a.eq a.routes
    (fun _ _ => (b _).trans (Nat.le_succ _)) (fun _ _ => Nat.add_le_add_right (b _) _))

theorem local_bound {n : ℕ} (r : ∀ y, (net.loadAt (edges A) T (pathSet f) y \ B).card ≤ n) :
    treewidth A ≤ 3+n := by
  apply width_le.mpr
  apply Net.route_width a.flat.linked.good a.tree a.eq a.routes
  · intro v _
    apply (a.congestion r _ (star A v) _).trans (Nat.add_le_add_right (star_limit _ _) _)
    intro e h c
    obtain ⟨t,m,z⟩ := c
    obtain ⟨p,d,w⟩ := mem_edges.mp (rim_sub _ m)
    exact ⟨p,d,mem_filter.mpr ⟨(a.parts _ h).1 d,hit_cell w z⟩⟩
  intro t m
  obtain ⟨p,_,d⟩ := mem_edges.mp (mem_sdiff.mp (a.sub m)).1
  obtain ⟨i,rfl⟩ := mem_sides.mp d
  have b := a.congestion r (.inr (side p i)) {p,p+dir i} (by
    intro e _ c
    obtain ⟨q,d,u⟩ := mem_edges.mp (rim_sub _ c)
    exact ⟨q,d,by simpa only [mem_insert,mem_singleton] using (side_cell _ _ _).mp u⟩)
  have two : ({p,p+dir i} : Finset Pt).card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
  omega

theorem upper : treewidth A ≤ 3+(enclosed A A).card := by
  apply a.local_bound
  intro u
  have s : net.loadAt (edges A) T (pathSet f) u \ B ⊆ (edges A \ T) \ B :=
    sdiff_subset_sdiff (filter_subset ..) (Subset.refl _)
  exact (card_le_card s).trans a.count.2.le
end RimParts

theorem Flat.width_upper (a : Flat A) : treewidth A ≤ 3+(enclosed A A).card := by
  obtain ⟨_,_,_,z⟩ := a.parts
  exact z.upper

theorem Flat.width_area (a : Flat A) : treewidth A ≤ A.card+1 := by
  obtain ⟨_,_,_,z⟩ := a.parts
  exact z.small

end Hex.Honey
