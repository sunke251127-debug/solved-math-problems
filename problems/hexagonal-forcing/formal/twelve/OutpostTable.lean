import OutpostFour

/-! An exhaustive obstruction on all six possible clipped central regions. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Outpost
open Seat
set_option maxRecDepth 20000
set_option maxHeartbeats 26000000

theorem blocked0 : banned cells4x0 := by
  unfold banned
  decide +kernel

theorem blocked1 : banned cells4x1 := by
  unfold banned
  decide +kernel

theorem blocked2 : banned cells4x2 := by
  unfold banned
  decide +kernel

theorem blocked3 : banned cells4x3 := by
  unfold banned
  decide +kernel

theorem blocked4 : banned cells4x4 := by
  unfold banned
  decide +kernel

theorem blocked5 : banned cells4x5 := by
  unfold banned
  decide +kernel

theorem blocked : OnStock banned grid4 :=
  OnStock.cons blocked0 (OnStock.cons blocked1 (OnStock.cons blocked2
    (OnStock.cons blocked3 (OnStock.cons blocked4 (OnStock.cons blocked5 (OnStock.nil _))))))

end Grow.Outpost
end Hex.Honey
