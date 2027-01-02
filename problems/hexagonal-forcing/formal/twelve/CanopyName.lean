import EstuaryCollision

/-! Candidate orders of unique reconstruction, with the standing hypothesis that k is at least three. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Canopy

def Admissible (k : ℕ) := k≤13 ∨ k=15 ∨ k=16 ∨ k=19 ∨ k=20 ∨ k=23

end Canopy

end Hex.Honey.Books
