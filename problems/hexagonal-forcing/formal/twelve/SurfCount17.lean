import SurfNumbers
import Surf17AEnd
import Surf17BEnd


/-! Both counts are evaluated from both matching quotients at k = 17. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 26000000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

open Books.Estuary

theorem totals17A : Totals Wave17A.board 17 1559924727808 5044224 := by
  apply count_at (o:=-Grow.Offshore17A.exitAt) Grow.Offshore17A.junction_report.1
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem totals17B : Totals Wave17B.board 17 2489676251136 762880 := by
  apply count_at (o:=-Grow.Offshore17B.exitAt) Grow.Offshore17B.junction_report.1
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem comparison17 :
    Different Wave17A.board Wave17B.board 17 1559924727808 5044224 2489676251136 762880 :=
  contrast Wave17A.cert Wave17B.cert (by decide) totals17A totals17B (by decide)

end Harbors

end Hex.Honey
