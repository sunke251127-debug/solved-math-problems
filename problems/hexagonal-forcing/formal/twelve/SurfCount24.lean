import SurfNumbers
import Surf24AEnd
import Surf24BEnd


/-! Both counts are evaluated from both matching quotients at k = 24. -/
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

theorem totals24A : Totals Wave24A.board 24 3011254113355694080 1971126272 := by
  apply count_at (o:=-Grow.Offshore24A.exitAt) Grow.Offshore24A.junction_report.1
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem totals24B : Totals Wave24B.board 24 1081992640959741952 1983118848 := by
  apply count_at (o:=-Grow.Offshore24B.exitAt) Grow.Offshore24B.junction_report.1
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem comparison24 :
    Different Wave24A.board Wave24B.board 24 3011254113355694080 1971126272 1081992640959741952 1983118848 :=
  contrast Wave24A.cert Wave24B.cert (by decide) totals24A totals24B (by decide)

end Harbors

end Hex.Honey
