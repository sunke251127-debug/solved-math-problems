import Patterns.GridPass

/-! Integer checks on each unordered pair of corners. The kernel verifies all reductions. -/

noncomputable section
namespace Patterns.Grid
open Finset Conv.Differences

set_option maxHeartbeats 2100000 in
theorem four_edge_kernel : Good (turn 4 2) fourEdge := by
  apply turn_good (by decide)
  simp only [fourEdge,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 2100000 in
theorem four_edge_slope : Good (tilt 4 4 0) fourEdge := by
  apply tilt_good (by decide)
  simp only [fourEdge,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Patterns.Grid
