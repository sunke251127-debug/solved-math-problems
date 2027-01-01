import RosetteCase0
import RosetteCase1
import RosetteCase2
import RosetteCase3
import RosetteCase4
import RosetteCase5

/-! Any choice of three separated badges on a four-port root must use the second chart. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Rosette
open Seat Outpost
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000

theorem classification : OnStock (fun B => tight B=true) grid4 :=
  OnStock.cons tight0 (OnStock.cons tight1 (OnStock.cons tight2
    (OnStock.cons tight3 (OnStock.cons tight4 (OnStock.cons tight5 (OnStock.nil _))))))

end Grow.Rosette
end Hex.Honey
