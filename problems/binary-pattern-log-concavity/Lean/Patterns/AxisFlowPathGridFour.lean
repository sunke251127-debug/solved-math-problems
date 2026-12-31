import Patterns.AxisFlowPathGridShort

/-!
# A triangular enclosure for two factors at width four

The coordinates are the sum and product of the two parameters. The hypotenuse joins the origin to the equal pair at the maximum sum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid RowGrid

variable {p h s n t i j a b d k : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace PathGrid

def triangle (d : ℤ) : List Grid.Corner :=
  [⟨0,0,0,0⟩,⟨0,2*d,0,0⟩,⟨0,2*d,0,d*d⟩]

set_option maxHeartbeats 9600000 in
theorem four_low : RowGrid.Valid 4 4 4 (triangle 10) := by
  apply RowGrid.checks_valid (by decide)
  simp only [triangle,RowGrid.checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 9600000 in
theorem four_high : RowGrid.Valid 4 4 8 (triangle 14) := by
  apply RowGrid.checks_valid (by decide)
  simp only [triangle,RowGrid.checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end PathGrid

end Patterns.Weighted.AxisFlow
