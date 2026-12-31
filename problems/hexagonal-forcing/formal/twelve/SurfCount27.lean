import SurfNumbers
import Surf27AEnd
import Surf27BEnd


/-! Both counts are evaluated from both matching quotients at k = 27. -/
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

theorem totals27A : Totals Wave27A.board 27 5941175021484376064 40505802752 := by
  apply count_at (o:=-Grow.Offshore27A.exitAt) Grow.Offshore27A.junction_report.1
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem totals27B : Totals Wave27B.board 27 14553618105147326464 48610484224 := by
  apply count_at (o:=-Grow.Offshore27B.exitAt) Grow.Offshore27B.junction_report.1
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem comparison27 :
    Different Wave27A.board Wave27B.board 27 5941175021484376064 40505802752 14553618105147326464 48610484224 :=
  contrast Wave27A.cert Wave27B.cert (by decide) totals27A totals27B (by decide)

end Harbors

end Hex.Honey
