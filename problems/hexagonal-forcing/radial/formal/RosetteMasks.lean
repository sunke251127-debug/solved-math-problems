import OutpostMasks

/-! A badge keeps a small separation test. Four distinguished badges retain the terminal cells and both eleven-cell extensions when present. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Rosette
open Seat Outpost
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000

structure Badge where
  hint : List Pt
  room : List Pt
  arms : List Pt
  deriving DecidableEq

def t0 : Badge := ⟨[(-3,3),(-2,2),(2,0),(5,-2),(5,0)],[(1,1),(2,0),(3,0),(3,1)],[(-3,3),(-3,5),(-2,2),(-2,3),(-2,4),(-2,5),(-1,3),(0,2),(0,3),(0,4),(1,3),(4,0),(4,2),(5,-2),(5,-1),(5,0),(5,1),(5,2),(6,-2),(6,0),(7,-1),(7,0)]⟩
def t1 : Badge := ⟨[(0,3),(2,-2),(3,-3)],[(0,2),(0,3),(1,1),(1,3)],[(-2,5),(-2,6),(-1,5),(-1,7),(0,4),(0,5),(0,6),(0,7),(1,5),(2,-2),(2,0),(2,4),(2,5),(3,-3),(3,-2),(3,-1),(3,0),(3,1),(4,-2),(4,0),(5,-3),(5,-2)]⟩
def t2 : Badge := ⟨[(-1,-1)],[],[]⟩
def t3 : Badge := ⟨[(-2,4),(-1,4),(2,-2),(5,-4)],[],[]⟩
def t4 : Badge := ⟨[(-4,5),(-2,2),(3,0),(4,-2)],[],[]⟩
def t5 : Badge := ⟨[(-2,4),(0,2),(2,-2),(3,-3)],[],[]⟩
def t6 : Badge := ⟨[(-2,3),(3,-2)],[],[]⟩
def t7 : Badge := ⟨[(-3,3),(-2,2),(4,-2),(4,0)],[],[]⟩

def long : List Badge := [t0,t1,t2,t3,t4,t5,t6,t7]

def d0 : Badge := ⟨[(-2,4)],[(0,2),(1,2)],[(-2,4),(-2,5),(-1,4),(-1,6),(0,3),(0,4),(0,5),(0,6),(1,4),(2,3),(2,4)]⟩
def d1 : Badge := ⟨[(4,-2)],[(2,0),(2,1)],[(3,0),(3,2),(4,-2),(4,-1),(4,0),(4,1),(4,2),(5,-2),(5,0),(6,-1),(6,0)]⟩
def d2 : Badge := ⟨[(-2,3)],[],[]⟩
def d3 : Badge := ⟨[(3,-2)],[],[]⟩

def short : List Badge := [d0,d1,d2,d3]

def kept (U V : List Pt) (b : Badge) :=
  (b.hint.all fun x => decide (x ∈ U++V)) &&
    (b.room.all fun x => decide (x ∈ U)) && (b.arms.all fun x => decide (x ∈ V))

def single (v : Link) :=
  stubs.all fun U =>
    let L := U.map v.side.pose.map
    if fence L v.room v.side=true then short.any (kept (beyond v.room) L) else true

def double (v : Triple) :=
  stubs.all fun U => stubs.all fun V =>
    let L := U.map v.west.pose.map
    let M := V.map v.east.pose.map
    if (fence L v.room v.west && fence M v.room v.east && apart L M)=true then
      long.any (kept (beyond v.room) (L++M)) else true

end Grow.Rosette
end Hex.Honey
