import BoughYardOrder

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

def list54B : List (List ℕ) := [
  [1,1,1,1,1,1,1,1],
  [1,1,1,1,1,1,1,2],
  [1,1,1,1,1,1,1,3],
  [1,1,1,1,1,1,2,3],
  [1,1,1,1,2,1,1,2],
  [1,1,1,1,2,1,2,3],
  [1,1,2,1,2,1,1,2],
  [1,1,2,1,2,1,2,3]]

theorem cert54B : Enough 13 1 2 3 list54B 2 := by
  refine ⟨⟨by decide,by decide,by decide⟩,rfl,?_,?_,?_,?_⟩
  · exact Yard.supports (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · exact Yard.supports (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  · decide +kernel
  decide +kernel

end Forests
end Hex.Honey
