import AreaPath

/-! The next end of the path after deleting its first region. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b x : D.Block} {S T : Finset D.Area}

theorem step_path (a : D.Alternates) (y : 1 < S.card) (l : D.LinkedOn S)
    (m : i ∈ S) (h : D.DistinctHues i) (p : t ∈ D.joint i) (n : t ∉ D.ties S i) :
    ∃ u j, D.ties S i={u} ∧ t ≠ u ∧ j ∈ S.erase i ∧ u ∈ D.joint j ∧
      u ∉ D.ties (S.erase i) j ∧ (i ∈ D.hubs ↔ j ∉ D.hubs) := by
  obtain ⟨u,v⟩ := D.ties_nonempty l y m
  obtain ⟨x,j,r,d,q⟩ := D.in_ties.mp v
  have ne : t ≠ u := fun e => n (e.symm ▸ v)
  have b : D.ties S i={u} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr v)
    intro z g
    have f := (D.in_ties.mp g).1
    have nz : z ≠ t := fun e => n (e ▸ g)
    exact mem_singleton.mpr (card_le_one.mp (D.thin_card h p) _ (mem_erase.mpr ⟨nz,f⟩)
      _ (mem_erase.mpr ⟨ne.symm,x⟩))
  refine ⟨u,j,b,ne,mem_erase.mpr ⟨d,r⟩,q,?_,a.opposite x q d.symm⟩
  intro g
  obtain ⟨_,k,e,s,w⟩ := D.in_ties.mp g
  have o := D.at_area.mpr (D.at_joint.mp w).1
  rw [a.neighbours x q d.symm,mem_insert,mem_singleton] at o
  exact s (o.resolve_left (mem_erase.mp e).1)

theorem last_path (a : D.Alternates) (w : D.ties S i={t}) :
    ∃ j ∈ S.erase i, t ∈ D.joint j ∧ t ∉ D.ties (S.erase i) j ∧
      (i ∈ D.hubs ↔ j ∉ D.hubs) := by
  obtain ⟨x,j,r,d,q⟩ := D.in_ties.mp (w.symm ▸ mem_singleton_self t)
  refine ⟨j,mem_erase.mpr ⟨d,r⟩,q,?_,a.opposite x q d.symm⟩
  intro g
  obtain ⟨_,k,e,s,y⟩ := D.in_ties.mp g
  have o := D.at_area.mpr (D.at_joint.mp y).1
  rw [a.neighbours x q d.symm,mem_insert,mem_singleton] at o
  exact s (o.resolve_left (mem_erase.mp e).1)

end Hex.Honey.World
