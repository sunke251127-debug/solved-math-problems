import RosetteFrame

/-! A kernel exclusion or exact classification in one of the six charts. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Rosette
open Seat Outpost
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000

theorem tight1 : tight cells4x1=true := by decide +kernel

end Grow.Rosette
end Hex.Honey
