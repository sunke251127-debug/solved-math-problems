import Patterns.PeakArithmetic

/-! Exact lower certificates for p = 37 through p = 46. -/

noncomputable section
namespace Patterns.Density.Peak
open Barrier

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem lower37 : DepthBound 37 1187300 := by
  peak_point 12.625188974, 0.924364384, 1.283367377

theorem lower38 : DepthBound 38 1187300 := by
  peak_point 12.607789560, 0.917938080, 1.262066865

theorem lower39 : DepthBound 39 1187300 := by
  peak_point 12.591333090, 0.911845027, 1.242440194

theorem lower40 : DepthBound 40 1187300 := by
  peak_point 12.575745752, 0.906059921, 1.224296600

theorem lower41 : DepthBound 41 1187300 := by
  peak_point 12.560961190, 0.900559958, 1.207473317

theorem lower42 : DepthBound 42 1187300 := by
  peak_point 12.546919584, 0.895324535, 1.191830610

theorem lower43 : DepthBound 43 1187300 := by
  peak_point 12.533566872, 0.890334990, 1.177247843

theorem lower44 : DepthBound 44 1187300 := by
  peak_point 12.520854077, 0.885574377, 1.163620312

theorem lower45 : DepthBound 45 1187300 := by
  peak_point 12.508736726, 0.881027272, 1.150856701

theorem lower46 : DepthBound 46 1187300 := by
  peak_point 12.497174344, 0.876679610, 1.138877002

end Patterns.Density.Peak
