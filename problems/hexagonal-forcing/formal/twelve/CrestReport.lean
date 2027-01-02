import CrestComplete
import WrenReport

/-! The exact 21-row total, all 46-cell sides, and the size of the complementary eleven rows. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem twenty_first :
    CountsClasses (Combined fullRows) 997659 ∧
    CountsClasses (fun A => Combined fullRows A ∧ Asymmetric A) 996147 ∧
    DirectCount (Combined fullRows) 1994794 :=
  combine thirteen_further eight_complete.1 eight_complete.2.1 eight_complete.2.2

theorem lower_twenty_one :
    997670≤Grow.N 10 ∧ CountsClasses (Tail fullRows) (Grow.N 10-997659) :=
  twenty_one_lower eight_complete.1 thirteen_further

theorem all46 : Sizes Has46 582646 1165292 :=
  count46 ShoreTree3.frequencies second_extremal wide_total

end Completion

end Hex.Honey.Grow.Saddle.Gauge
