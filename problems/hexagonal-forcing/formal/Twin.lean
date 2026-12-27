import Obstruction

/-! Two defect-free sectors cannot charge the same internal corner
of a terminal larger than four cells. This uses no classification
of the rest of the terminal. -/
namespace Hex.Honey.World.Dock
open Finset
open scoped Classical
variable {D : World} {i j : D.Area} {t : D.Gate} {F : Chart (D.hue t.val)}
    (A : D.Dock i t F)
include A

theorem one_side (h : D.Trim t) (d : (D.figures i).D=0)
    (B : D.Dock j t F.wing) (g : (D.figures j).D=0) :
    F.f (0,-1) ∉ D.bare i := by
  have n : i ≠ j := by
    rintro rfl
    have a := (D.sector i).unique_touch (h.small i)
      ((D.sector i).tag_eq.mpr ⟨A.pos,A.tag⟩) ((D.sector i).tag_eq.mpr ⟨B.pos,B.tag⟩)
    exact F.ne (by decide +kernel : ((0,0):Pt) ≠ (2,0)) a
  have p : F.f (2,0) ∈ D.rest := zone_sub j B.pos
  have w : F.f (3,-2) ∈ D.seen j ∨ F.f (2,-2) ∈ D.seen j :=
    B.swap.reach h g (zone_sub i A.pos)
  have x := A.reach h d p
  have z : F.f (3,-2) ∈ D.seen j := by
    refine w.resolve_right (fun y => ?_)
    rcases x with b|b
    · exact A.avoids h (by decide +kernel) (.inr (by decide +kernel)) n B.link y b
    · exact A.avoids h (by decide +kernel) (.inl rfl) n B.link y b
  apply (A.window h d).side_clear (A.halo_block h (mem_union_right _ p))
  · exact A.avoids h (by decide +kernel) (.inr (by decide +kernel)) n B.link z
  · exact A.avoids h (by decide +kernel) (.inl rfl) n B.link z
  · exact A.excluded h (by decide +kernel) (.inr (by decide +kernel)) (by decide +kernel)
      (mem_union_right _ p) A.left (by decide +kernel)

theorem no_tail (h : D.Trim t) (d : (D.figures i).D=0)
    (B : D.Dock j t F.wing) (g : (D.figures j).D=0)
    (v : F.f (0,2) ∈ D.room t.val) : F.f (-1,3) ∉ D.room t.val := by
  intro a
  exact (A.window h d).back.elim (A.swap.break_side h d v a) (A.one_side h d B g)

set_option maxHeartbeats 1500000 in
theorem small_pair (h : D.Trim t) (d : (D.figures i).D=0)
    (B : D.Dock j t F.wing) (g : (D.figures j).D=0) :
    (D.room t.val).card ≤ 4 := by
  let U : Finset Pt := {F.f (1,0),F.f (0,1),F.f (1,1),F.f (0,2)}
  have m : F.f (1,0) ∈ U := mem_insert_self ..
  have x : F.f (0,1) ∈ U := mem_insert_of_mem (mem_insert_self ..)
  have v : F.f (1,1) ∈ U := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..))
  have z : F.f (0,2) ∈ U := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
    (mem_singleton_self _)))
  have o : F.f (0,0) ∉ D.room t.val := disjoint_left.mp (D.diff i t) A.pos
  have p : F.f (2,0) ∉ D.room t.val := disjoint_left.mp (D.diff j t) B.pos
  have u : F.f (1,-1) ∉ D.room t.val := fun a => A.pair.edge_blank h.slim (mem_union_left _ a)
  have u' : F.f (-1,1) ∉ D.room t.val := fun a => A.swap.pair.edge_blank h.slim (mem_union_left _ a)
  have l : F.f (2,-1) ∉ D.room t.val := A.no_forward h d
  have l' : F.f (-1,2) ∉ D.room t.val := A.swap.no_forward h d
  have r : F.f (1,2) ∉ D.room t.val := B.no_forward h g
  have s : F.f (2,1) ∉ D.room t.val := fun a => B.pair.edge_blank h.slim (mem_union_left _ a)
  have C : D.Dock i t F.wing.swap.wing := ⟨A.pos,A.right,A.left⟩
  have e : D.room t.val ⊆ U := by
    intro q b
    refine h.slim.disk.linked (· ∈ U) ?_ _ A.left m _ b
    intro a ha y hy j ay
    simp only [U,mem_insert,mem_singleton] at ay
    rcases ay with rfl|rfl|rfl|rfl <;>
      obtain ⟨i,rfl⟩ := F.back j <;>
      rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
        rfl|rfl|rfl|rfl|rfl|rfl
    · exact (p hy).elim
    · exact v
    · exact x
    · exact (o hy).elim
    · exact (u hy).elim
    · exact (l hy).elim
    · exact v
    · exact z
    · exact (l' hy).elim
    · exact (u' hy).elim
    · exact (o hy).elim
    · exact m
    · exact (s hy).elim
    · exact (r hy).elim
    · exact z
    · exact x
    · exact m
    · exact (p hy).elim
    · exact (r hy).elim
    · exact (B.swap.no_tail h g C d ha hy).elim
    · exact (A.no_tail h d B g ha hy).elim
    · exact (l' hy).elim
    · exact x
    · exact v
  exact (card_le_card e).trans (by
    unfold U
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le))))))

end Hex.Honey.World.Dock
