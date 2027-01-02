import ReedComplete
import ShoreTree8
import ShoreTree9
import ShoreTree18

/-! Eight further certified rows of the order-ten classification. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem row_eight : CountsClasses (OfTree 8) 37115 := ShoreTree8.verified.number
theorem row_nine : CountsClasses (OfTree 9) 51199 := ShoreTree9.verified.number
theorem row_eighteen : CountsClasses (OfTree 18) 124360 := ShoreTree18.verified.number

theorem eight_further : CountsClasses (Part moreRows) 281188 :=
  long_add row_eight row_nine row_eighteen first_five

end Completion

end Hex.Honey.Grow.Saddle.Gauge
