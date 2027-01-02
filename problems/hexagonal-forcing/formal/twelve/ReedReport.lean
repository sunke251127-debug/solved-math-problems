import ReedComplete
import TrioReport

/-! All the drawings with two 33- or 37-cell sides, and the expanded total. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem thirteenth :
    CountsClasses (Combined fiveRows) 320539 ∧
    CountsClasses (fun A => Combined fiveRows A ∧ Asymmetric A) 319027 ∧
    DirectCount (Combined fiveRows) 640554 :=
  combine first_five eight_complete.1 eight_complete.2.1 eight_complete.2.2

theorem lower_thirteen :
    320558≤Grow.N 10 ∧ CountsClasses (Tail fiveRows) (Grow.N 10-320539) :=
  thirteen_lower eight_complete.1 first_five

theorem first_extremal : Sizes Double 122022 243640 :=
  double_sizes ShoreTree6.frequencies ShoreTree7.frequencies ShoreTree30.frequencies

end Completion

end Hex.Honey.Grow.Saddle.Gauge
