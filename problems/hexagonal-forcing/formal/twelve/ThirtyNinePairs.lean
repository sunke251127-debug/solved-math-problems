import TreeTenWitnesses
import BookPurity

/-! At order ten there are exactly 32 weighted trees and exactly 39 tree and stabilizer pairs. No count of individual geometric realizations is needed to prove this. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open World PointGroup Census16
open scoped Classical
variable {A B : Finset Pt} {x y : Frame} {u v : Label} {D : World} {i j : D.Area}

open Grow.TenTrees

theorem examples_checked : List.Forall₂ Presents bookPairs examples := checks

theorem examples_distinct :
    examples.length=39 ∧
    examples.Pairwise (fun L M => ¬Congruent L.toFinset M.toFinset) ∧
    ∀ L ∈ examples, Optimal L.toFinset 10 := by
  refine ⟨rfl,separated_lists examples_checked thirty_nine.1,?_⟩
  intro L m
  obtain ⟨_,_,h⟩ := lookup_right examples_checked m
  exact h.1.1

theorem tree_realized : (∃ A, Exhibits A x) ↔ x ∈ shelf := by
  refine ⟨fun ⟨_,h⟩ => h.2.1,fun m => ?_⟩
  obtain ⟨A,v,_⟩ := unrestricted examples_checked m
  exact ⟨A,v⟩

theorem tree_and_motion :
    (∃ A, Exhibits A x ∧ HasLabel A u) ↔
    x ∈ shelf ∧
      (u=plain ∨ (capable x ∧ (u=rotation ∨ u=reflection)) ∨
        (x=sheet 30 ∧ u=still)) := by
  have y := exact_records (r:=(x,u)) examples_checked
  constructor
  · rintro ⟨A,v,h⟩
    exact ⟨v.2.1,(options_ten v.2.1).mp (y.mp ⟨A,v,h⟩)⟩
  rintro ⟨v,h⟩
  exact y.mpr ((options_ten v).mpr h)

theorem exact_tree_count :
    (shelf.toFinset.card=32 ∧ ∀ z, z ∈ shelf ↔ ∃ A, Exhibits A z) ∧
    (bookPairs.toFinset.card=39 ∧ ∀ r, r ∈ bookPairs ↔ ∃ A, Describes A r) :=
  ⟨⟨(List.toFinset_card_of_nodup distinct_frames).trans length_shelf,
    fun _ => tree_realized.symm⟩,
   ⟨(List.toFinset_card_of_nodup thirty_nine.1).trans thirty_nine.2,
    fun _ => (exact_records examples_checked).symm⟩⟩

end Hex.Honey.Books
