import WorldRun
import RunCount
import Components
import TreeExact

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World)

noncomputable def tops := univ.filter D.Ends
abbrev Gate := ↥D.tops
theorem inTops {b} : b ∈ D.tops ↔ D.Ends b := by simp [tops]
theorem gate (t : D.Gate) : D.Ends t.val := D.inTops.mp t.property

noncomputable def terminals : Pieces D.Gate where
  set t := D.room t.val
  non t := D.end_non (D.gate t)
  link t := (D.end_flat (D.gate t)).linked
  sep := by
    intro a b n
    rw [D.end_verts (D.gate a),D.end_verts (D.gate b),disjoint_left]
    intro v h g
    exact n (Subtype.ext (((D.labelled.mp h).2.symm.trans (D.labelled.mp g).2)))

noncomputable def rest := D.A \ D.terminals.all
abbrev Area := Zone D.rest
theorem all_sub : D.terminals.all ⊆ D.A := by
  intro p m
  obtain ⟨t,h⟩ := D.terminals.at_all.mp m
  exact D.room_sub t.val h
theorem rest_sub : D.rest ⊆ D.A := sdiff_subset
theorem room_sep : Disjoint D.rest D.terminals.all :=
  disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2
theorem full : D.rest ∪ D.terminals.all=D.A := sdiff_union_of_subset D.all_sub
theorem area_sub (i : D.Area) : i.val ⊆ D.A := (zone_sub i).trans D.rest_sub
theorem diff (i : D.Area) (t : D.Gate) : Disjoint i.val (D.room t.val) :=
  D.room_sep.mono (zone_sub i) (D.terminals.suball t)

noncomputable def split : Partition D.Area D.Gate where
  C := regions D.rest
  T := D.terminals
  source t := D.end_flat (D.gate t)
  dis := by rw [regions_all];exact D.room_sep
  flat := by rw [regions_all,D.full];exact D.flat
  positive := by
    intro i t p
    rw [segs_symm] at p
    rw [join_symm]
    exact D.joined (D.gate t) (D.area_sub i) (D.diff i t).symm p

theorem area_flat (i : D.Area) : Flat i.val := D.split.remaining_flat i
theorem tree_count :
    (∑ i, (D.split.neighbors i).card)+1=Fintype.card D.Area+Fintype.card D.Gate :=
  D.split.is_tree
theorem interface (i : D.Area) (t : D.Gate) :
    joinN i.val (D.room t.val)=if 0 < segs i.val (D.room t.val) then 1 else 0 :=
  D.split.exact_join i t
theorem area_size :
    D.A.card=(∑ i : D.Area, i.val.card)+(∑ t : D.Gate, (D.room t.val).card) := by
  have a : D.split.total=D.A := by
    change (regions D.rest).all ∪ D.terminals.all=D.A
    rw [regions_all,D.full]
  exact (congrArg Finset.card a).symm.trans D.split.count_area

theorem exposure (i : D.Area) (t : D.Gate) :
    along (D.room t.val) i.val =
      lengthT i.val (D.room t.val)+(if 0 < segs i.val (D.room t.val) then 1 else 0) :=
  by rw [← D.interface];exact ((D.end_runs (D.gate t) (D.area_sub i) (D.diff i t)).count).2.2
end Hex.Honey.World
