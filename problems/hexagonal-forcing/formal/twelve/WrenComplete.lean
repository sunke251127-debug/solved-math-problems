import WrenJoin
import LarkComplete
import ShoreTree10
import ShoreTree19

/-! Add two rows with 20- and 37-cell sides simultaneously. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem row_ten : CountsClasses (OfTree 10) 43512 := ShoreTree10.verified.number
theorem row_nineteen : CountsClasses (OfTree 19) 107298 := ShoreTree19.verified.number

theorem ten_further : CountsClasses (Part bothRows) 431998 :=
  add_last_two row_ten row_nineteen eight_further

theorem both_lengths : Sizes Crossed 150810 301620 :=
  cross_sizes ShoreTree10.frequencies ShoreTree19.frequencies

end Completion

end Hex.Honey.Grow.Saddle.Gauge
