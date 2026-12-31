import ReefJoin
import ShoreTree12
import ShoreTree24

/-! The tree classes with both a 37-cell side and two 24-cell sides. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem row_twelve : CountsClasses (OfTree 12) 141698 := ShoreTree12.verified.number
theorem row_twenty_four : CountsClasses (OfTree 24) 55493 := ShoreTree24.verified.number

theorem both_lengths : Sizes HasTwin 197191 394382 :=
  twin_sizes ShoreTree12.frequencies ShoreTree24.frequencies

end Completion

end Hex.Honey.Grow.Saddle.Gauge
