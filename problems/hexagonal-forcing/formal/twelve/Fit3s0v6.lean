import AvoidSlot

/-! Containment check against each possible larger clip, including every reflected orientation. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {c : Bool} {F : Chart c}


namespace Grow
set_option maxRecDepth 16000
set_option maxHeartbeats 40000000

theorem no_slot0in6 : NoSlot best3_0 best4_6 := by
  unfold NoSlot
  decide +kernel

theorem no_slot0in7 : NoSlot best3_0 best4_7 := by
  unfold NoSlot
  decide +kernel

end Grow

end Hex.Honey
