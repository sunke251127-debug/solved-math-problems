import OneMass
import HarborPortA
import HarborPortB
import HarborPortC
import HarborPortD

/-! Four independently counted spectra. Translation to the common exit preserves the number of maximum sets and the frequency attaining the minimum. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
-- Match the depth used by the four Port*.start proofs of the same translated boards.
set_option maxRecDepth 10000
set_option maxHeartbeats 22000000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

open Frontier

def Counts (A : Finset Pt) (n m : ℕ) := (maxima A).card=n ∧ frequency A 14=m

theorem from_report {L : List Pt} {P : Poly} {n m : ℕ} (r : Report L 119 P)
    (e : translated L.toFinset o=A) (v : Poly.total P=n) (h : Poly.atD P 14=m) :
    Counts A n m := by
  have c : Congruent L.toFinset A := ⟨_,(⟨o,0,false⟩ : Pose).chart,e.symm⟩
  exact ⟨c.max_count.trans (r.count.trans v),(c.frequencies 14).trans ((r.bins _).trans h)⟩

theorem PortA.totals : Counts PortA.board 809385984 237504 := by
  apply from_report (o:=-Grow.Harbor14A.exitAt) Grow.Harbor14A.junction_report.1
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem PortB.totals : Counts PortB.board 1491927040 69120 := by
  apply from_report (o:=-Grow.Harbor14B.exitAt) Grow.Harbor14B.junction_report.1
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem PortC.totals : Counts PortC.board 4720566272 38144 := by
  apply from_report (o:=-Grow.Harbor14C.exitAt) Grow.Harbor14C.junction_report.1
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem PortD.totals : Counts PortD.board 2672021504 149120 := by
  apply from_report (o:=-Grow.Harbor14D.exitAt) Grow.Harbor14D.junction_report.1
  · decide +kernel
  · decide +kernel
  decide +kernel

end Harbors

end Hex.Honey
