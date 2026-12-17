import Patterns.GridPass

/-! Integer checks on each unordered pair of corners. The kernel verifies all reductions. -/

noncomputable section
namespace Patterns.Grid
open Finset Conv.Differences

set_option maxHeartbeats 950000 in
theorem three_plain_kernel : Good (turn 3 1) threePlain := by
  apply turn_good (by decide)
  simp only [threePlain,two,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 950000 in
theorem three_plain_slope : Good (tilt 3 3 0) threePlain := by
  apply tilt_good (by decide)
  simp only [threePlain,two,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 950000 in
theorem three_edge_kernel : Good (turn 3 1) threeEdge := by
  apply turn_good (by decide)
  simp only [threeEdge,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 950000 in
theorem three_edge_slope : Good (tilt 3 3 0) threeEdge := by
  apply tilt_good (by decide)
  simp only [threeEdge,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Patterns.Grid
