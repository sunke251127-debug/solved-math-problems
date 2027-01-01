import RosetteStone

/-! The ordered triple of anchor cells has exactly one placement inside the 24-cell patch. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Rosette
open Seat Outpost
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000

def pointA : Pt := (-1,7)
def pointB : Pt := (2,9)
def pointC : Pt := (6,2)

def aiming (q : Pt) (i : I) (b : Bool) : Pose :=
  ⟨q-Chart.rot i (if b then (pointA.2,pointA.1) else pointA),i,b⟩

theorem triangle :
    pointA ∈ kernelCells ∧ pointB ∈ kernelCells ∧ pointC ∈ kernelCells := by
  decide +kernel

theorem aim_test :
    ∀ q ∈ kernelCells, ∀ (i : I) (b : Bool),
      (aiming q i b).map pointC ∈ kernelCells →
      (aiming q i b).map pointB ∈ kernelCells →
      q=pointA ∧ i=0 ∧ b=false := by decide +kernel

end Grow.Rosette
end Hex.Honey
