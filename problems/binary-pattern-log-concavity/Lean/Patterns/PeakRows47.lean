import Patterns.PeakArithmetic

/-! Exact lower certificates for p = 47 through p = 55. -/

noncomputable section
namespace Patterns.Density.Peak
open Barrier

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem lower47 : DepthBound 47 1187300 := by
  peak_point 12.486130018, 0.872518534, 1.127610817

theorem lower48 : DepthBound 48 1187300 := by
  peak_point 12.475570018, 0.868532272, 1.116995955

theorem lower49 : DepthBound 49 1187300 := by
  peak_point 12.465463459, 0.864710021, 1.106977266

theorem lower50 : DepthBound 50 1187300 := by
  peak_point 12.455782012, 0.861041851, 1.097505671

theorem lower51 : DepthBound 51 1187300 := by
  peak_point 12.446499642, 0.857518619, 1.088537351

theorem lower52 : DepthBound 52 1187300 := by
  peak_point 12.437592387, 0.854131892, 1.080033055

theorem lower53 : DepthBound 53 1187300 := by
  peak_point 12.429038151, 0.850873880, 1.071957523

theorem lower54 : DepthBound 54 1187300 := by
  peak_point 12.420816531, 0.847737373, 1.064278986

theorem lower55 : DepthBound 55 1187190.2024 := by
  peak_point 12.412908656, 0.844715693, 1.056968748

end Patterns.Density.Peak
