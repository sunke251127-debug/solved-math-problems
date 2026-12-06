import EditCode.Row12Ranges
import EditCode.Double13Enumerate
open EditCode

theorem Row12Leaves.P463.T000000 : Row12.Blocked (Double13.generate [Double13.plan 4 6 3]) 0 (Double13.generate [Double13.plan 4 6 3]).size :=
  Row12.blocked_of_check (by native_decide)
