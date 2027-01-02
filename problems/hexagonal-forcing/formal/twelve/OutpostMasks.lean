import OutpostTiles

/-! Small sets of forced occupied cells for the two types of terminals incident to the center. Only the implications of these finite covers are used. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Outpost
open Seat
set_option maxRecDepth 20000
set_option maxHeartbeats 26000000

def twins : Stock := [[(-2,2)],[(2,-3)],[(4,-2)],[(-2,4),(0,2)]]
def threes : Stock := [[(-1,-1)],[(0,3),(3,-3)],[(-4,5),(-2,3),(4,-2)],
  [(-3,3),(-2,2),(4,0)],[(-2,4),(0,4),(3,-2),(5,-4)]]

def apart (L M : List Pt) := L.all fun x => M.all (skip3 x)

def fence (L M : List Pt) (s : Seat) :=
  L.all fun p => if p=s.1 then true else M.all (skip3 p)

def beyond (B : List Pt) := B.filter fun p => decide (p ∉ basePair)

def hits (T : Stock) (L : List Pt) := T.any fun U => U.all fun x => decide (x ∈ L)

def bridge (v : Link) :=
  stubs.all fun U =>
    let L := U.map v.side.pose.map
    if fence L v.room v.side=true then hits twins (beyond v.room ++ L) else true

def fork (v : Triple) :=
  stubs.all fun U => stubs.all fun V =>
    let L := U.map v.west.pose.map
    let M := V.map v.east.pose.map
    if (fence L v.room v.west && fence M v.room v.east && apart L M)=true then
      hits threes (beyond v.room ++ L ++ M) else true

theorem two_ok : bridges.all bridge=true := by decide +kernel

end Grow.Outpost
end Hex.Honey
