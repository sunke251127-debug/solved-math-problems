import RosetteFrame

/-! Coordinates of the distinguished 24 cells and of the five forced eleven-cell pieces. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Rosette
open Seat Outpost
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000

def swing : Pose := ⟨(8,-4),1,true⟩

def kernelCells : Finset Pt :=
  cells4x1.toFinset ∪ (gate left).toFinset ∪ (gate right).toFinset ∪ (gate top).toFinset

def starter : Finset Pt :=
  kernelCells ∪ (wings left).toFinset ∪ (wings right).toFinset ∪ (wings top).toFinset

theorem card_gate : (gate left).toFinset.card=6 ∧ (gate right).toFinset.card=6 ∧
    (gate top).toFinset.card=4 := by decide +kernel

theorem card_kernel : kernelCells.card=24 := by decide +kernel

theorem card_starter : starter.card=79 := by decide +kernel

def Rotates (x y : Print) :=
  (gate x).toFinset.image swing.map=(gate y).toFinset ∧
  (wings x).toFinset.image swing.map=(wings y).toFinset

theorem swing_center : cells4x1.toFinset.image swing.map=cells4x1.toFinset := by
  decide +kernel

theorem swing_w : Rotates left right := by unfold Rotates;decide +kernel
theorem swing_e : Rotates right left := by unfold Rotates;decide +kernel
theorem swing_n : Rotates top bottom := by unfold Rotates;decide +kernel

end Grow.Rosette
end Hex.Honey
