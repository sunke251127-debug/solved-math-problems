import CovePage
import Table10
import Table11
import Table12
import Table13

/-! The four level certificates already used at order six discharge the last premise of the 33,531-class census. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow
open Saddle Saddle.Gauge
namespace ShoreTree1
abbrev family := CovePage.family

theorem verified : Result (OfTree 1) family ⟨33531,0,0,0⟩ := by
  have v : Level 11 pool11 := advance level10 (by decide) table10
  have w : Level 12 pool12 := advance v (by decide) table11
  have t : Level 13 pool13 := advance w (by decide) table12
  exact CovePage.assemble_one t table13

theorem frequencies : Frequencies 1 ⟨33531,0,0,0⟩ := verified.count

end ShoreTree1

end Grow

end Hex.Honey
