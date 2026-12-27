import FuseTree

/-! Gluing decompositions when the common vertices all lie on a common edge. -/
namespace Hex
open Finset
open scoped Classical

namespace Net
variable {α β γ δ : Type} {G : Net α β} {A : Finset α} {E : Finset β} {n : ℕ}
variable {T : Finset β} {via : β → Finset β} {v : α} {e : β}

variable {S : Finset α}

theorem Decomposition.running_all (D : G.Decomposition A E) (v : α) :
    D.tree.Subtree D.nodes D.links (fun x => v ∈ D.bag x) := by
  by_cases m : v ∈ A
  · exact D.running _ m
  exact fun _ _ _ h t => (m (D.sub _ h t)).elim

theorem HasWidth.glue [DecidableEq α] [DecidableEq β] (a : G.HasWidth A E n)
    (b : G.HasWidth S T n) (l : e ∈ E) (r : e ∈ T)
    (only : ∀ v ∈ A, v ∈ S → G.hit v e) : G.HasWidth (A ∪ S) (E ∪ T) n := by
  obtain ⟨D,d⟩ := a
  obtain ⟨F,f⟩ := b
  obtain ⟨x,u,s,t⟩ := D.edges _ l
  obtain ⟨y,m,p,q⟩ := F.edges _ r
  let K : G.Decomposition (A ∪ S) (E ∪ T) := {
    Node := D.Node ⊕ F.Node, Link := Option (D.Link ⊕ F.Link)
    tree := D.tree.fused F.tree x y, nodes := mids D.nodes F.nodes, links := jointLinks D.links F.links
    good := fused_good D.good F.good u m, acyclic := joint_card D.acyclic F.acyclic
    bag := Sum.elim D.bag F.bag
    sub := by
      rintro (i|i) h
      · exact (D.sub _ (at_left.mp h)).trans subset_union_left
      exact (F.sub _ (at_right.mp h)).trans subset_union_right
    cover := by
      intro v h
      rcases mem_union.mp h with k|k
      · obtain ⟨i,a,b⟩ := D.cover _ k
        exact ⟨.inl i,at_left.mpr a,b⟩
      obtain ⟨i,a,b⟩ := F.cover _ k
      exact ⟨.inr i,at_right.mpr a,b⟩
    edges := by
      intro z h
      rcases mem_union.mp h with k|k
      · obtain ⟨i,a,b⟩ := D.edges _ k
        exact ⟨.inl i,at_left.mpr a,b⟩
      obtain ⟨i,a,b⟩ := F.edges _ k
      exact ⟨.inr i,at_right.mpr a,b⟩
    running := by
      intro v _
      apply fused_subtree (D.running_all v) (F.running_all v) u m
      intro i hi hv j hj jv
      rcases only v (D.sub i hi hv) (F.sub j hj jv) with rfl|rfl
      · exact ⟨s,p⟩
      exact ⟨t,q⟩
  }
  refine ⟨K,?_⟩
  rintro (i|i) h
  · exact d i (at_left.mp h)
  exact f i (at_right.mp h)
end Net
end Hex
