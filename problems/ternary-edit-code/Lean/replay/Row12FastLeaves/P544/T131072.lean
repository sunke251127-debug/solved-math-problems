import EditCode.Row12Cached
import EditCode.Double13Enumerate
open EditCode

theorem Row12FastLeaves.P544.T131072 : Row12.Blocked (Double13.generate [Double13.plan 5 4 4]) 131072 (Double13.generate [Double13.plan 5 4 4]).size :=
  Row12.blocked_of_fastCheck (by native_decide)
