import RosetteMasks

/-! All binary layouts and both orientations at the far end. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Rosette
open Seat Outpost
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000

theorem single_ok : bridges.all single=true := by decide +kernel

end Grow.Rosette
end Hex.Honey
