import RadialScale
import DeltaEqual
import TideGround

/-! Read all grouped widths from cells, including repeated values within one triple. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}

open Pendants Grow Books.Sections

theorem panel_card (A X : Finset Pt) (L : Loads) :
    (panel A X L).card=(spots A X).card := by
  rw [panel,Multiset.card_map]
  rfl

theorem real_widths (d : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    center (panel D.A (D.room t.val) [])=D.widths t := by
  let X := D.room t.val
  let j (i : D.Area) := if m : i ∈ D.adjacentAreas t then
      (pin_from d a m).choose else (0 : Pt)
  have ok (i) (m : i ∈ D.adjacentAreas t) :
      j i ∈ spots D.A X ∧ Inc D i t (j i) (basin D.A X (j i)) := by
    rw [show j i=(pin_from d a m).choose from dif_pos m]
    exact (pin_from d a m).choose_spec
  have inj : Set.InjOn j ↑(D.adjacentAreas t) := by
    intro i l u r e
    have h := (ok i l).2.1
    rw [e] at h
    exact D.split.C.unique_cell h (ok u r).2.1
  have eq : spots D.A X=(D.adjacentAreas t).image j := by
    symm
    apply eq_of_subset_of_card_le
    · intro p b
      obtain ⟨i,m,rfl⟩ := mem_image.mp b
      exact (ok _ m).1
    rw [card_image_of_injOn inj,D.area_card t]
    exact le_of_eq (spots_size (by omega) a t)
  have size (i) (m : i ∈ D.adjacentAreas t) :
      (basin D.A X (j i)).card=D.breadth t i+2 := by
    obtain ⟨_,_,U,V,b,s⟩ := (ok _ m).2
    exact one_volume d a m (show Holds D i t (basin D.A X (j i)).card from
      ⟨U,V,b,congrArg Finset.card s⟩) (D.breadth_hit d a m)
  change center (panel D.A X [])=_
  apply Multiset.ext.mpr
  intro w
  rw [center,panel,Multiset.map_map,eq,count_map,sum_image inj,widths,count_map]
  refine sum_congr rfl fun i m => ?_
  simp only [Function.comp_apply,charge,size _ m,add_zero,Nat.add_sub_cancel]

theorem value_forks (d : 3≤k) (a : Optimal D.A k) (r : Multiset ℕ) :
    value D.A [] (three r)=D.forkSizes.count r := by
  let f := fun t : D.Gate => D.room t.val
  have s : windows D.A=univ.image f := by
    ext X
    rw [mem_image]
    constructor
    · intro h
      obtain ⟨t,j⟩ := Good.room (D:=D) ⟨k,d,a⟩ h
      exact ⟨t,mem_univ _,j⟩
    rintro ⟨t,_,rfl⟩
    exact win.mpr (pattern_here (by omega) a t)
  have i : Function.Injective f := by
    intro t u h
    obtain ⟨x,m⟩ := D.terminals.non t
    exact D.terminals.unique_cell m (show x ∈ f u from h ▸ (show x ∈ f t from m))
  rw [value,s,sum_image (i.injOn),forkSizes,count_map,forks,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  dsimp only [three,f]
  rw [real_widths d a,panel_card,spots_size (by omega) a]

end Radial
end Hex.Honey
