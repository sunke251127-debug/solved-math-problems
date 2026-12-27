import CellWidth
import ChartEdge

/-! Rigid motions of the infinite grid carry decompositions with them. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

theorem Chart.image_width {c} (F : Chart c) (A : Finset Pt) :
    treewidth (A.image F.f) ≤ treewidth A := by
  obtain ⟨D,w⟩ := has_treewidth A
  have pair (a b) (h : Touch A a b) : ∃ i ∈ D.nodes, a ∈ D.bag i ∧ b ∈ D.bag i := by
    obtain ⟨n,e,m,l,r⟩ := h
    obtain ⟨i,k,d,t⟩ := D.edges e m
    refine ⟨i,k,?_,?_⟩ <;> unfold Net.hit at l r <;> grind
  let U : net.Decomposition (verts (A.image F.f)) (edges (A.image F.f)) := {
    Node := D.Node, Link := D.Link
    tree := D.tree, nodes := D.nodes, links := D.links
    good := D.good, acyclic := D.acyclic
    bag := fun u => (D.bag u).image F.point
    sub := fun i m => by rw [← F.verts_image]; exact image_mono F.point (D.sub i m)
    cover := by
      intro v h
      rw [← F.verts_image] at h
      obtain ⟨u,t,rfl⟩ := mem_image.mp h
      obtain ⟨i,b,q⟩ := D.cover _ t
      exact ⟨i,b,mem_image_of_mem _ q⟩
    edges := by
      intro e h
      have a : Touch (A.image F.f) (net.left e) (net.right e) :=
        ⟨by simp [net,B,W],e,h,.inl rfl,.inr rfl⟩
      have b := F.inverse.touch a
      rw [F.unimage] at b
      obtain ⟨i,t,l,r⟩ := pair _ _ b
      exact ⟨i,t,mem_image.mpr ⟨_,l,F.repoint _⟩,mem_image.mpr ⟨_,r,F.repoint _⟩⟩
    running := by
      intro v h
      rw [← F.verts_image] at h
      obtain ⟨u,t,rfl⟩ := mem_image.mp h
      simp only [mem_image,F.point_inj.eq_iff,exists_eq_right]
      exact D.running _ t
  }
  exact width_le.mpr ⟨U,fun i m => card_image_le.trans (w i m)⟩

theorem Congruent.treewidth_eq (c : Congruent A S) : treewidth A=treewidth S := by
  obtain ⟨_,F,rfl⟩ := c
  have u := F.inverse.image_width (A.image F.f)
  rw [F.unimage] at u
  exact le_antisymm u (F.image_width _)
end Hex.Honey
