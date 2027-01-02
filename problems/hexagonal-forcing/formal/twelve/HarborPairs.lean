import HarborDouble
import HarborTotals
import HarborPortAEnd
import HarborPortBEnd
import HarborPortCEnd
import HarborPortDEnd

/-! Two pairs on 119 cells. Histogram equality does not determine the weighted incidence tree, the number of maximum independent sets or the number attaining the forcing minimum. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

theorem first_pair : Collision PortA.board PortB.board 14 :=
  (PortA.cert.pair (L:=PortA.result) PortB.cert (by decide)).base (by decide)
    PortA.start.opt PortB.start.opt

theorem second_pair : Collision PortC.board PortD.board 14 :=
  (PortC.cert.pair (L:=PortC.result) PortD.cert (by decide)).base (by decide)
    PortC.start.opt PortD.start.opt

theorem four_drawings :
    ∃ A B C D : Finset Pt, Collision A B 14 ∧ Collision C D 14 ∧
      Counts A 809385984 237504 ∧ Counts B 1491927040 69120 ∧
      Counts C 4720566272 38144 ∧ Counts D 2672021504 149120 :=
  ⟨_,_,_,_,first_pair,second_pair,PortA.totals,PortB.totals,PortC.totals,PortD.totals⟩

theorem gap (n : ℕ) :
    evaluate (pick n) PortA.result=evaluate (pick n) PortC.result+1 := by
  have a : 68+n≠55 := by omega
  have b : 77+n≠55 := by omega
  have c : 90+n≠55 := by omega
  have d : 99+n≠55 := by omega
  simp [PortA.result,PortC.result,evaluate,pick,addSize,hit,a,b,c,d]

theorem two_at_every_step (n : ℕ) : Double (14+4*n) :=
  of_records PortA.cert PortB.cert PortC.cert PortD.cert gap n

end Harbors

end Hex.Honey
