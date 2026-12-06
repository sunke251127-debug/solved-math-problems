import EditCode.Row12Ranges
import EditCode.Double13Enumerate
open EditCode

theorem Row12Leaves.P535.T032768 : Row12.Blocked (Double13.generate [Double13.plan 5 3 5]) 32768 (Double13.generate [Double13.plan 5 3 5]).size :=
  Row12.blocked_of_check (by native_decide)
