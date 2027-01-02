import TideCycle

/-! Kernel-checked rejection of all normalized integral scales at these increments. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
theorem no_step7 : NoStep 7 := by decide +kernel

theorem no_step8 : NoStep 8 := by decide +kernel

end Shores.Grading

end Hex.Honey
