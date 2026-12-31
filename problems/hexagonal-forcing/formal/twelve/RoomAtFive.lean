import RoomWindow
import Bank5Group2
import Bank5Group3
import Bank5Group9

/-! The three four-cell terminals already occur at order five. The underlying coordinates and their optimality come from the earlier verified bank. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

theorem fifth16 : RealAt 5 16 := by
  have a : Optimal fig5_29.toFinset 5 := verified5_29.1
  refine ⟨_,a,of_window
    (X:=([(2,10),(3,9),(3,10),(4,9)] : List Pt).toFinset)
    (J:=([(2,10),(3,9),(3,10),(4,9),(4,8),(4,10)] : List Pt).toFinset) a (by decide) ?_ ?_ ?_⟩ <;>
    decide +kernel

theorem fifth26 : RealAt 5 26 := by
  have a : Optimal fig5_31.toFinset 5 := verified5_31.1
  refine ⟨_,a,of_window
    (X:=([(5,8),(5,9),(6,7),(6,9)] : List Pt).toFinset)
    (J:=([(5,8),(5,9),(6,7),(6,9),(5,7),(5,10)] : List Pt).toFinset) a (by decide) ?_ ?_ ?_⟩ <;>
    decide +kernel

theorem fifth34 : RealAt 5 34 := by
  have a : Optimal fig5_90.toFinset 5 := verified5_90.1
  refine ⟨_,a,of_window
    (X:=([(4,13),(4,14),(4,15),(5,12)] : List Pt).toFinset)
    (J:=([(4,13),(4,14),(4,15),(5,12),(4,12),(5,14)] : List Pt).toFinset) a (by decide) ?_ ?_ ?_⟩ <;>
    decide +kernel

end Grow.Rooms

end Hex.Honey
