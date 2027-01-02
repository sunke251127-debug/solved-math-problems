import Patterns.PeakArithmetic

/-! Exact lower certificates for p = 56 through p = 64. -/

noncomputable section
namespace Patterns.Density.Peak
open Barrier

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem lower56 : DepthBound 56 1187224.0945 := by
  peak_point 12.405297049, 0.841802639, 1.050000821

theorem lower57 : DepthBound 57 1187300 := by
  peak_point 12.397965497, 0.838992454, 1.043351612

theorem lower58 : DepthBound 58 1187300 := by
  peak_point 12.390898946, 0.836279776, 1.036999652

theorem lower59 : DepthBound 59 1187300 := by
  peak_point 12.384083391, 0.833659613, 1.030925365

theorem lower60 : DepthBound 60 1187300 := by
  peak_point 12.377505794, 0.831127308, 1.025110859

theorem lower61 : DepthBound 61 1187300 := by
  peak_point 12.371154000, 0.828678510, 1.019539753

theorem lower62 : DepthBound 62 1187300 := by
  peak_point 12.365016661, 0.826309151, 1.014197017

theorem lower63 : DepthBound 63 1187300 := by
  peak_point 12.359083176, 0.824015425, 1.009068838

theorem lower64 : DepthBound 64 1187300 := by
  peak_point 12.353343624, 0.821793764, 1.004142497

end Patterns.Density.Peak
