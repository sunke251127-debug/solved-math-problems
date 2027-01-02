import PierRoute
import TwoMarks

/-! A single empty list suffices to discard a socket even when its partner uses a different stock. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow Charge Frontier
variable {D : List Pt} {Z W V : Stock} {s t : Seat}

theorem JoinsAt.vacantL (v : Accepts D s W []) : JoinsAt Z D s t W V := by
  intro X x b
  obtain ⟨_,n,_⟩ := v X x b
  contradiction

theorem JoinsAt.vacantR (v : Accepts D t V []) : JoinsAt Z D s t W V := by
  intro _ _ _ Y y b
  obtain ⟨_,n,_⟩ := v Y y b
  contradiction

end Hex.Honey
