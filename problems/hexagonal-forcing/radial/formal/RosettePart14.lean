import RosetteMasks

/-! Test four stub orientations for each of two trivalent layouts. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Rosette
open Seat Outpost
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000

theorem chunk14 : ((tripods.drop 14).take 2).all double=true := by decide +kernel

end Grow.Rosette
end Hex.Honey
