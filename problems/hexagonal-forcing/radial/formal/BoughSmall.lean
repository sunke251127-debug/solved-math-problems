import BoughList54A
import BoughList54B
import BoughList58
import BoughRange
import GroveSum13

/-! All order-54 ambiguity consists of precisely two disjoint lists of respective lengths twenty and eight. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
def class54A := (samples 13 1 1 4 list54A).toFinset
def class54B := (samples 13 1 2 3 list54B).toFinset

theorem size54A : class54A.card=20 := samples_count cert54A.distinct _ _ _ _
theorem size54B : class54B.card=8 := samples_count cert54B.distinct _ _ _ _
theorem separate54 : Disjoint class54A class54B := cert54A.apart cert54B (by decide)

theorem census54 : census 13=class54A ∪ class54B := by
  obtain ⟨t,d⟩ := cert54A.together cert54B (by decide)
  exact (eq_of_subset_of_card_le t (bound54.trans_eq d.symm)).symm

theorem count54 : (census 13).card=28 := by
  rw [census54,card_union_of_disjoint separate54,size54A,size54B]

theorem exactly54 :
    (∃ Z, AmbiguousRecord 54 Z T) ↔
      (∃ L ∈ list54A, sheet 469 1 1 4 (↑L)=T) ∨
      (∃ L ∈ list54B, sheet 469 1 2 3 (↑L)=T) := by
  change Mixed 13 T ↔ _
  rw [← census_in,census54,mem_union,class54A,class54B,List.mem_toFinset,
    List.mem_toFinset,samples,samples,List.mem_map,List.mem_map]
  rfl

theorem fiber54A : fiber 13 (Shores.Five.trace 469 1 1 4)=class54A := by
  refine Subset.antisymm ?_ cert54A.fiber
  intro T p
  have h := fiber_in.mp p
  have d := census_in.mpr (show Mixed 13 T from ⟨_,h⟩)
  rw [census54,mem_union] at d
  rcases d with d|d
  · exact d
  have e := h.unique (fiber_in.mp (cert54B.fiber d))
  have q := Shores.Five.recovered cert54A.valid cert54B.valid rfl rfl e
  omega

theorem fiber54B : fiber 13 (Shores.Five.trace 469 1 2 3)=class54B := by
  refine Subset.antisymm ?_ cert54B.fiber
  intro T p
  have h := fiber_in.mp p
  have d := census_in.mpr (show Mixed 13 T from ⟨_,h⟩)
  rw [census54,mem_union] at d
  rcases d with d|d
  · have e := h.unique (fiber_in.mp (cert54A.fiber d))
    have q := Shores.Five.recovered cert54B.valid cert54A.valid rfl rfl e
    omega
  exact d

end Forests
end Hex.Honey
