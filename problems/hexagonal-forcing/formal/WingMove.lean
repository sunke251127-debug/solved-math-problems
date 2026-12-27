import TailCheck

namespace Hex.Honey.World
open Finset Grow
open scoped Classical

variable (D : World) {i j : D.Area} {t : D.Gate} {F : Chart (D.hue t.val)}
  {S W : Stock}

theorem at_origin (h : D.Dock i t F) : F.f 0 ∈ D.branchBody i t :=
  mem_sdiff.mpr ⟨mem_union_left _ h.pos,fun y =>
    disjoint_left.mp (D.diff i t) h.pos (mem_filter.mp y).1⟩

theorem front_pair (h : (D.sector i).Compact) (r : D.Dock i t F) :
    (D.sector i).sight t=basePair.toFinset.image F.f := by
  rw [← r.two_cells h]
  simp [basePair]

theorem wing_placed (h : D.Trim t) (d : D.numRegion t=2)
    (n : i ≠ j) (m : t ∈ D.split.neighbors i) (r : D.Dock j t F)
    (b : D.BranchList i t S) (v : TailList S W) :
    ∃ Z ∈ W, D.wing j i t=Z.toFinset.image F.f := by
  obtain ⟨L,g,y,G,u,e⟩ := D.shared_layout h d n m r
  obtain ⟨B,x,o⟩ := b G u
  have z : G.f 0=F.f L.side.1 := by rw [e,Function.comp_apply,Seat.home]
  have a : D.branchBody i t=(turned L.side B).toFinset.image F.f := by
    rw [o,e,turned,map_list,image_image]
  have test : Apart (D.branchBody i t \ {G.f 0}) (insert (F.f 0) (D.room t.val)) := by
    intro p l q f
    rcases mem_insert.mp f with rfl|f
    · exact D.body_separated n m r.link _ (mem_sdiff.mp l).1 _ (D.at_origin r)
    exact D.body_free (h.small i) u _ l _ f
  have check : addon L B ∈ W := by
    apply v L g B x
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,image_singleton,List.toFinset_cons,image_insert,← a,← z,← y]
    exact test
  refine ⟨_,check,?_⟩
  rw [wing,addon,List.toFinset_append,without_set,image_union,image_sdiff _ _ F.inj,
    ← a,← y,D.front_pair (h.small j) r]
end Hex.Honey.World