import Patterns.AxisFlowPackCover

/-!
# The two extreme widths of the compact calculation

One chart suffices at width two. At width 54 the intervals
are separated by 3, 10/3, 17/5, 7/2 and 4 in the mean variable.
All seven computations use the kernel on closed natural terms.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem verify2_1 : test 2 0 1 1 0 102 = true := by decide +kernel

theorem cover2 {g : ℝ} (hg : 0 ≤ g) : Covered 2 g := by
  exact cover (g:=g) verify2_1 (by decide) (by simpa using hg)
    (by norm_num)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem verify54_1 : test 54 0 1 3 1 808 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem verify54_2 : test 54 3 1 10 3 1385 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem verify54_3 : test 54 10 3 17 5 1726 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem verify54_4 : test 54 17 5 7 2 1669 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem verify54_5 : test 54 7 2 4 1 1293 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem verify54_6 : test 54 4 1 1 0 895 = true := by decide +kernel

theorem cover54 {g : ℝ} (hg : 0 ≤ g) : Covered 54 g := by
  by_cases h0 : (1:ℝ)*g < 3
  · exact cover (g:=g) verify54_1 (by decide) (by simpa using hg)
      (by simpa using h0)
  by_cases h1 : (3:ℝ)*g < 10
  · exact cover (g:=g) verify54_2 (by decide) (by simpa using le_of_not_gt h0)
      (by simpa using h1)
  by_cases h2 : (5:ℝ)*g < 17
  · exact cover (g:=g) verify54_3 (by decide) (by simpa using le_of_not_gt h1)
      (by simpa using h2)
  by_cases h3 : (2:ℝ)*g < 7
  · exact cover (g:=g) verify54_4 (by decide) (by simpa using le_of_not_gt h2)
      (by simpa using h3)
  by_cases h4 : (1:ℝ)*g < 4
  · exact cover (g:=g) verify54_5 (by decide) (by simpa using le_of_not_gt h3)
      (by simpa using h4)
  exact cover (g:=g) verify54_6 (by decide) (by simpa using le_of_not_gt h4)
    (by norm_num)

end Packed
end Patterns.Weighted.AxisFlow
