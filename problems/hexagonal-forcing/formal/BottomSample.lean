import BottomSmall

/-! Test the natural-number decoder on two counts with an identical first moment. -/
namespace Hex.Honey.Radial
open Finset Charge Grow
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {k n r z : ℕ} {W L : List ℕ} {A B : Finset Pt}

set_option maxHeartbeats 10000000 in
theorem guess17 :
    guess 17 2864256={[1,1,0,0],[0,0,1,1]} ∧
    guess 17 2864384={[1,0,1,0],[0,1,0,1]} ∧ guess 17 2864257=∅ := by
  decide +kernel

end Hex.Honey.Radial
