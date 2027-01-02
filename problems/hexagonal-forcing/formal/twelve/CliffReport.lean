import CliffComplete
import CrestReport

/-! The size of the union of the first twenty-five certified catalogues. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem seventeen_further : CountsClasses (Part pairedRows) 1604405 :=
  add_paired row_eleven row_twenty_five row_twenty_six row_thirty_one thirteen_further

theorem twenty_fifth :
    CountsClasses (Combined pairedRows) 1856430 ∧
    CountsClasses (fun A => Combined pairedRows A ∧ Asymmetric A) 1854918 ∧
    DirectCount (Combined pairedRows) 3712336 :=
  combine seventeen_further eight_complete.1 eight_complete.2.1 eight_complete.2.2

theorem lower_twenty_five :
    1856437≤Grow.N 10 ∧ CountsClasses (Tail pairedRows) (Grow.N 10-1856430) :=
  twenty_five_lower eight_complete.1 seventeen_further

end Completion

end Hex.Honey.Grow.Saddle.Gauge
