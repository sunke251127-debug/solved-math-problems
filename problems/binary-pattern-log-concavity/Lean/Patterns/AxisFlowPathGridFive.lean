import Patterns.AxisFlowPathGridFour

/-!
# The four-slot comparison at width five

The maximum sum is twenty-six, so the largest permitted pair product is 169.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid RowGrid

variable {p h s n t i j a b d k : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace PathGrid

set_option maxHeartbeats 9600000 in
theorem five : RowGrid.Valid 5 4 4 (triangle 13) := by
  apply RowGrid.checks_valid (by decide)
  simp only [triangle,RowGrid.checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end PathGrid

end Patterns.Weighted.AxisFlow
