import TrioComplete
import AsterReport

/-! Twelve disjoint complete rows and twenty further realized classes. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem twelve_rows :
    CountsClasses (Combined threeRows) 284352 ∧
    CountsClasses (fun A => Combined threeRows A ∧ Asymmetric A) 282840 ∧
    DirectCount (Combined threeRows) 568180 :=
  combine census eight_complete.1 eight_complete.2.1 eight_complete.2.2

theorem lower_twelve :
    284372≤Grow.N 10 ∧ CountsClasses (Tail threeRows) (Grow.N 10-284352) :=
  advance eight_complete.1 census

end Completion

end Hex.Honey.Grow.Saddle.Gauge
