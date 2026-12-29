import JointTableCheck

/-! Sixteen labels single out one residue class in each period. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

set_option maxHeartbeats 8000000

theorem table_sixteen : ∀ k ∈ Icc 1 62, tally k=16 ↔ k%48=18 := by
  decide +kernel

theorem table_fourteen : tally 14=14 ∧ tally 62=15 := by
  decide +kernel

end Ternary

end Hex.Honey
