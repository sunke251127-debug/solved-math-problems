import RadialRun

/-! Certify the first contact by a separating line and at most a small explicit list of cells near it. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial

open ThreeArms (rise)
variable {A X K : Finset Pt} {u : Pt}

theorem close_start (s : Screen (A \ K) 0 X u)
    (n : Apart K X) (f : Screen A 0 (rise u X) u) : Clear A X u := by
  refine ⟨?_,f⟩
  have b := s.gap 1 1
  simp only [column,rise,image_empty,union_empty] at b
  intro x m y t d
  by_cases r : x ∈ K
  · exact n x r y t d
  exact b x (mem_sdiff.mpr ⟨m,r⟩) y t d

end Radial
end Hex.Honey
