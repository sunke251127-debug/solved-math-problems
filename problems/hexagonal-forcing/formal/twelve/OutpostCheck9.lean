import OutpostMasks

/-! A separate kernel check for two ordered three-way layouts. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Outpost
set_option maxRecDepth 20000
set_option maxHeartbeats 26000000

theorem chunk18 : ((tripods.drop 18).take 2).all fork=true := by decide +kernel

end Grow.Outpost
end Hex.Honey
