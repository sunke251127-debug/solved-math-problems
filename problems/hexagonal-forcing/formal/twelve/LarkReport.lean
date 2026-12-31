import LarkComplete
import ReedReport

/-! Unconditional counts on the extremal families. Every further row has at least one realized drawing. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem sixteenth :
    CountsClasses (Combined moreRows) 533213 ∧
    CountsClasses (fun A => Combined moreRows A ∧ Asymmetric A) 531701 ∧
    DirectCount (Combined moreRows) 1065902 :=
  combine eight_further eight_complete.1 eight_complete.2.1 eight_complete.2.2

theorem lower_sixteen :
    533229≤Grow.N 10 ∧ CountsClasses (Tail moreRows) (Grow.N 10-533213) :=
  sixteen_lower eight_complete.1 eight_further

theorem second_extremal : Sizes Nested 235138 470276 :=
  nested_sizes ShoreTree2.frequencies ShoreTree8.frequencies ShoreTree9.frequencies ShoreTree18.frequencies

theorem seven_types : Sizes Longest 357160 713916 :=
  long_sizes first_extremal second_extremal

end Completion

end Hex.Honey.Grow.Saddle.Gauge
