import CutLoad
import RoomSpots
import Pendant

/-! The only crossings of a cut on the lattice run from its incident terminal to its incident region. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {U : Finset D.Gate} {V : Finset D.Area} {x y : Pt}

theorem shore_sub (U : Finset D.Gate) (V : Finset D.Area) :
    D.sectionCells U V ⊆ D.A := by
  intro p m
  rcases mem_union.mp m with a|b
  · obtain ⟨j,_,u⟩ := D.split.C.mem.mp a
    exact D.area_sub j u
  obtain ⟨t,_,u⟩ := D.terminals.mem.mp b
  exact D.room_sub t.val u

theorem shore_off (c : D.IsCut i t U V) : Disjoint i.val (D.sectionCells U V) := by
  refine disjoint_left.mpr ?_
  intro x m p
  rcases mem_union.mp p with a|b
  · obtain ⟨j,v,g⟩ := D.split.C.mem.mp a
    exact c.2.1 ((D.split.C.unique_cell g m) ▸ v)
  exact disjoint_left.mp D.split.dis (D.split.C.suball i m) (D.terminals.merge_sub _ b)

theorem shore_ends (c : D.IsCut i t U V) :
    D.room t.val ⊆ D.sectionCells U V :=
  (D.terminals.subset c.1).trans subset_union_right

theorem shore_edge (c : D.IsCut i t U V)
    (m : x ∈ D.sectionCells U V) (n : y ∈ D.A) (r : Adj x y)
    (g : y ∉ D.sectionCells U V) :
    x ∈ D.room t.val ∧ y ∈ i.val := by
  have a : y ∈ D.split.C.all ∪ D.terminals.all := by
    change y ∈ (regions D.rest).all ∪ D.terminals.all
    rwa [regions_all,D.full]
  rcases mem_union.mp m with l|l
  · obtain ⟨j,s,f⟩ := D.split.C.mem.mp l
    refine False.elim (g ?_)
    rcases mem_union.mp a with u|u
    · obtain ⟨h,p⟩ := D.split.C.at_all.mp u
      exact mem_union_left _ (D.split.C.subset ((D.split.C.unique_adj f p r) ▸ s) p)
    obtain ⟨v,p⟩ := D.terminals.at_all.mp u
    have w := (D.split.at_i j v).mpr ((D.split.adj j v).mpr ⟨x,f,y,p,r⟩)
    exact mem_union_right _ (D.terminals.subset ((c.2.2 j v w).mpr (.inl s)) p)
  obtain ⟨v,s,f⟩ := D.terminals.mem.mp l
  rcases mem_union.mp a with u|u
  · obtain ⟨j,p⟩ := D.split.C.at_all.mp u
    have w := (D.split.at_i j v).mpr ((D.split.adj j v).mpr ⟨y,p,x,f,r.symm⟩)
    rcases (c.2.2 j v w).mp s with b|⟨rfl,rfl⟩
    · exact False.elim (g (mem_union_left _ (D.split.C.subset b p)))
    exact ⟨f,p⟩
  obtain ⟨h,p⟩ := D.terminals.at_all.mp u
  exact False.elim (g (mem_union_right _ (D.terminals.subset ((D.terminals.unique_adj f p r) ▸ s) p)))

end Hex.Honey.World
