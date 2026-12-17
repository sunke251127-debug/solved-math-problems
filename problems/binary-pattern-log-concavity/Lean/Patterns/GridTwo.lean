import Patterns.GridPass

/-! Integer checks on each unordered pair of corners. The kernel verifies all reductions. -/

noncomputable section
namespace Patterns.Grid
open Finset Conv.Differences

set_option maxHeartbeats 950000 in
theorem two_plain_kernel : Good (turn 2 2) (two 0 4) := by
  apply turn_good (by decide)
  simp only [two,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 950000 in
theorem two_edge_kernel : Good (turn 2 2) (two 1 1) := by
  apply turn_good (by decide)
  simp only [two,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 950000 in
theorem two_plain_slope : Good (tilt 2 2 0) (two 0 1) := by
  apply tilt_good (by decide)
  simp only [two,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 950000 in
theorem two_edge_slope : Good (tilt 2 2 0) (two 1 1) := by
  apply tilt_good (by decide)
  simp only [two,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 950000 in
theorem two_padded : Good (tilt 2 4 1) (two 0 4) := by
  apply tilt_good (by decide)
  simp only [two,pairs,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Patterns.Grid
