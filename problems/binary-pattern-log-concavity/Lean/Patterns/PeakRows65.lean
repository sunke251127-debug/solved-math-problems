import Patterns.PeakArithmetic

/-! Exact lower certificates for p = 65 through p = 74. -/

noncomputable section
namespace Patterns.Density.Peak
open Barrier

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem lower65 : DepthBound 65 1187300 := by
  peak_point 12.347788717, 0.819640822, 0.999406263

theorem lower66 : DepthBound 66 1187300 := by
  peak_point 12.342409746, 0.817553455, 0.994849300

theorem lower67 : DepthBound 67 1187300 := by
  peak_point 12.337198538, 0.815528712, 0.990461581

theorem lower68 : DepthBound 68 1187300 := by
  peak_point 12.332147419, 0.813563812, 0.986233817

theorem lower69 : DepthBound 69 1187300 := by
  peak_point 12.327249169, 0.811656140, 0.982157386

theorem lower70 : DepthBound 70 1187300 := by
  peak_point 12.322496998, 0.809803229, 0.978224278

theorem lower71 : DepthBound 71 1187300 := by
  peak_point 12.317884508, 0.808002754, 0.974427038

theorem lower72 : DepthBound 72 1187300 := by
  peak_point 12.313405666, 0.806252517, 0.970758723

theorem lower73 : DepthBound 73 1187300 := by
  peak_point 12.309054784, 0.804550443, 0.967212853

theorem lower74 : DepthBound 74 1187300 := by
  peak_point 12.304826487, 0.802894570, 0.963783379

end Patterns.Density.Peak
