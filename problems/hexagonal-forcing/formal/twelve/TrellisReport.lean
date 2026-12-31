import TrellisCounts
import GableEnd

/-! Certified frequencies of all ternary signatures at order ten. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

open Census16 PointGroup

theorem census : ∀ i : Fin 5, CountsClasses (Family i) (mass i) :=
  combine Completion.classification_ten.1 ShoreTree13.verified.number ShoreTree20.verified.number
    ShoreTree27.verified.number ShoreTree29.verified.number ShoreTree32.verified.number SignedList.count

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
