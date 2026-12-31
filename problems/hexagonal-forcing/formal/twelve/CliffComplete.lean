import CliffJoin
import ShoreTree11
import ShoreTree25
import ShoreTree26
import ShoreTree31

/-! The four newly covered rows on the same six-port centre. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem row_eleven : CountsClasses (OfTree 11) 179939 := ShoreTree11.verified.number
theorem row_twenty_five : CountsClasses (OfTree 25) 240433 := ShoreTree25.verified.number
theorem row_twenty_six : CountsClasses (OfTree 26) 219936 := ShoreTree26.verified.number
theorem row_thirty_one : CountsClasses (OfTree 31) 218463 := ShoreTree31.verified.number

theorem paired_total : Sizes HasPair 858771 1717542 :=
  paired_sizes ShoreTree11.frequencies ShoreTree25.frequencies ShoreTree26.frequencies ShoreTree31.frequencies

end Completion

end Hex.Honey.Grow.Saddle.Gauge
