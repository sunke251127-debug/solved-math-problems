import Patterns.AxisFlowPathPairsArrange

/-!
# Two and three slots at widths four and five

Check the local minor and the Newton comparison at the endpoints of each parameter interval.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid RowGrid

variable {p h s n t i j a b d k : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace PathGrid

set_option maxHeartbeats 4200000 in
theorem four_two : RowGrid.Valid 4 2 4 (Grid.two 0 6) := by
  apply RowGrid.checks_valid (by decide)
  simp only [Grid.two,RowGrid.checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 4200000 in
theorem four_three : RowGrid.Valid 4 3 4 (Grid.two 0 12) := by
  apply RowGrid.checks_valid (by decide)
  simp only [Grid.two,RowGrid.checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 4200000 in
theorem five_short : RowGrid.Valid 5 2 3 (Grid.two 0 3) := by
  apply RowGrid.checks_valid (by decide)
  simp only [Grid.two,RowGrid.checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 4200000 in
theorem five_two : RowGrid.Valid 5 2 4 (Grid.two 0 5) := by
  apply RowGrid.checks_valid (by decide)
  simp only [Grid.two,RowGrid.checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 4200000 in
theorem five_three : RowGrid.Valid 5 3 4 (Grid.two 0 10) := by
  apply RowGrid.checks_valid (by decide)
  simp only [Grid.two,RowGrid.checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end PathGrid

end Patterns.Weighted.AxisFlow
