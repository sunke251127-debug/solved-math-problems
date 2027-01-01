import BoughYardOrder
import GroveSum12

/-! One choice per distinct histogram. The original order within each concatenation certifies attainability. A short key certifies distinctness. -/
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
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

def list50 : List (List ℕ) := [
  [1,1,1,1,1,1,1],
  [1,1,1,1,1,1,2],
  [1,1,1,1,1,1,3],
  [1,1,1,1,1,2,3],
  [1,1,2,1,1,1,2],
  [1,1,2,1,1,2,3]]

theorem cert50 : Enough 12 2 1 2 list50 2 := by
  refine ⟨⟨by decide,by decide,by decide⟩,rfl,?_,?_,?_,?_⟩
  · exact Yard.supports (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · exact Yard.supports (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · decide +kernel
  decide +kernel

theorem census50 : census 12=(samples 12 2 1 2 list50).toFinset :=
  cert50.complete bound50

theorem count50 : (census 12).card=6 :=
  cert50.exact bound50

theorem exactly50 :
    (∃ Z, AmbiguousRecord 50 Z T) ↔
      ∃ L ∈ list50, sheet 434 2 1 2 (↑L)=T := by
  change Mixed 12 T ↔ _
  rw [← census_in,census50,List.mem_toFinset,samples,List.mem_map]
  rfl

end Forests
end Hex.Honey
