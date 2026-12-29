import StripTest

/-! One of six possible truncations at a positive four-port area. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Grow
set_option maxHeartbeats 22000000
set_option maxRecDepth 8000

theorem home3 : OnlyHome BoxBase2.cells cells4x3 := by
  unfold OnlyHome
  decide +kernel

end Ternary

end Hex.Honey
