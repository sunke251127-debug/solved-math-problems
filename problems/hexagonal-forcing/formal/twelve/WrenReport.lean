import WrenComplete
import LarkReport

/-! Eighteen rows of the order-ten classification. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem eighteenth :
    CountsClasses (Combined bothRows) 684023 ∧
    CountsClasses (fun A => Combined bothRows A ∧ Asymmetric A) 682511 ∧
    DirectCount (Combined bothRows) 1367522 :=
  combine ten_further eight_complete.1 eight_complete.2.1 eight_complete.2.2

theorem lower_eighteen :
    684037≤Grow.N 10 ∧ CountsClasses (Tail bothRows) (Grow.N 10-684023) :=
  eighteen_lower eight_complete.1 ten_further

end Completion

end Hex.Honey.Grow.Saddle.Gauge
