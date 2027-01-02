import AsterNine
import SummitAll

/-! Nine complete order-ten rows and 23 further pairwise inequivalent drawings. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem nine :
    CountsClasses (Combined {14}) 252557 ∧
    CountsClasses (fun A => Combined {14} A ∧ Asymmetric A) 251045 ∧
    DirectCount (Combined {14}) 504590 :=
  combine ninth_row eight_complete.1 eight_complete.2.1 eight_complete.2.2

theorem lower_nine :
    252580≤Grow.N 10 ∧ CountsClasses (Tail {14}) (Grow.N 10-252557) :=
  enriched eight_complete.1

end Completion

end Hex.Honey.Grow.Saddle.Gauge
