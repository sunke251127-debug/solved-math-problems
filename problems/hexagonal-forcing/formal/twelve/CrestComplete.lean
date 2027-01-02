import CrestLength
import CrestSharp
import WrenComplete
import ShoreTree14
import ShoreTree16
import ShoreTree22

/-! Thirteen further complete rows beyond the original eight. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem row_fourteen : CountsClasses (OfTree 14) 58635 := ShoreTree14.verified.number
theorem row_sixteen : CountsClasses (OfTree 16) 74285 := ShoreTree16.verified.number
theorem row_twenty_two : CountsClasses (OfTree 22) 180716 := ShoreTree22.verified.number

theorem thirteen_further : CountsClasses (Part fullRows) 745634 :=
  add_deep row_fourteen row_sixteen row_twenty_two ten_further

theorem wide_total : Sizes Deep 313636 627272 :=
  deep_sizes ShoreTree14.frequencies ShoreTree16.frequencies ShoreTree22.frequencies

end Completion

end Hex.Honey.Grow.Saddle.Gauge
