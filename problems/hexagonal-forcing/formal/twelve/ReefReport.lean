import ReefComplete
import CliffReport

/-! Twenty-seven complete rosters. Only five types, each with a three-way gate, remain. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem nineteen_further : CountsClasses (Part twiceRows) 1801596 :=
  add_twice row_twelve row_twenty_four seventeen_further

theorem twenty_seventh :
    CountsClasses (Combined twiceRows) 2053621 ∧
    CountsClasses (fun A => Combined twiceRows A ∧ Asymmetric A) 2052109 ∧
    DirectCount (Combined twiceRows) 4106718 :=
  combine nineteen_further eight_complete.1 eight_complete.2.1 eight_complete.2.2

theorem lower_twenty_seven :
    2053626≤Grow.N 10 ∧ CountsClasses (Tail twiceRows) (Grow.N 10-2053621) :=
  twenty_seven_lower eight_complete.1 nineteen_further

end Completion

end Hex.Honey.Grow.Saddle.Gauge
