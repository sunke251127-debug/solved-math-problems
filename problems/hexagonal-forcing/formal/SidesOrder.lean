import NearOrder
namespace Hex.Honey
open Finset
variable {e : Seg} {u v : V} {c : Bool} {p : Pt} {i : I}

theorem sideA (p : Pt) (i : I) : net.hit (corner p i) (side p i) :=
  (side_hit ..).mpr (.inl rfl)
theorem sideB (p : Pt) (i : I) : net.hit (corner p i) (side p (i+1)) :=
  (side_hit ..).mpr (.inr (congrArg _ ((show ∀ i : I, i+1-1=i by decide +kernel) i)))
theorem sideC (p : Pt) (i : I) : net.hit (corner p (i-1)) (side p i) :=
  (side_hit ..).mpr (.inr rfl)

namespace World
variable (D : World)
theorem dir_arc (m : e ∈ D.E) (l : net.hit u e) (r : net.hit v e)
    (a : u.1=c) (b : v.1= !c) : D.view c (D.lab u) (D.lab v) := by
  have h := D.direct c m
  unfold origin at h
  rwa [(hit_eq a e).mp l,(hit_eq b e).mp r] at h

theorem prev_arc (m : p ∈ D.A) (a : tint i=c) :
    D.view c (D.lab (corner p i)) (D.lab (corner p (i-1))) :=
  D.dir_arc (has_edge m i) (sideA ..) (sideC ..) a (by rw [corner_tint,prev_tint,a])
theorem next_arc (m : p ∈ D.A) (a : tint i=c) :
    D.view c (D.lab (corner p i)) (D.lab (corner p (i+1))) :=
  D.dir_arc (has_edge m (i+1)) (sideB ..) (sideA ..) a (by rw [corner_tint,diff_tint,a])

theorem pair_eq (h : D.selectedEdge e) (a : net.hit u e) (b : net.hit v e) :
    D.lab u=D.lab v := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · rfl
  · exact D.matched h
  · exact (D.matched h).symm
  · rfl

theorem matched_next (m : D.selectedEdge (side p (i+1))) :
    D.lab (corner p i)=D.lab (corner p (i+1)) := D.pair_eq m (sideB ..) (sideA ..)
theorem unmatched (a : D.lab u ≠ D.lab v) (l : net.hit u e) (r : net.hit v e) :
    ¬ D.selectedEdge e := fun m => a (D.pair_eq m l r)
theorem force_right (m : p ∈ D.A) (i : I) (a : ¬D.selectedEdge (side p i))
    (b : ¬ D.selectedEdge (third p i)) : D.selectedEdge (side p (i+1)) := by
  obtain ⟨d,h,g⟩ := D.chosen (has_vertex m i)
  have r := star_edges (D.edge_sub h) g
  simp only [fork,mem_insert,mem_singleton] at r
  rcases r with rfl|rfl|rfl
  · exact (a h).elim
  · exact h
  · exact (b h).elim
end World
end Hex.Honey
