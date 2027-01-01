import BoughYardOrder
import GroveSum11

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

def list46 : List (List ℕ) := [
  [1,1,1,1,1,1],
  [1,1,1,1,1,2],
  [1,1,1,1,1,3],
  [1,1,1,1,2,3],
  [1,1,2,1,1,2],
  [1,1,2,1,2,3]]

theorem cert46 : Enough 11 1 1 3 list46 2 := by
  refine ⟨⟨by decide,by decide,by decide⟩,rfl,?_,?_,?_,?_⟩
  · exact Yard.supports (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · exact Yard.supports (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · decide +kernel
  decide +kernel

theorem census46 : census 11=(samples 11 1 1 3 list46).toFinset :=
  cert46.complete bound46

theorem count46 : (census 11).card=6 :=
  cert46.exact bound46

theorem exactly46 :
    (∃ Z, AmbiguousRecord 46 Z T) ↔
      ∃ L ∈ list46, sheet 399 1 1 3 (↑L)=T := by
  change Mixed 11 T ↔ _
  rw [← census_in,census46,List.mem_toFinset,samples,List.mem_map]
  rfl

end Forests
end Hex.Honey
