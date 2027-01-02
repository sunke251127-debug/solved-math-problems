import LarkUnion
import TrioComplete
import ShoreTree7

/-! The seventh tree closes a thirteenth disjoint row. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

theorem row_seven : CountsClasses (OfTree 7) 36187 := ShoreTree7.verified.number

theorem first_five : CountsClasses (Part fiveRows) 68514 :=
  short_add row_seven census

end Completion

end Hex.Honey.Grow.Saddle.Gauge
