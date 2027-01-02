import ShoreCensus
import EstuaryTransfer

/-! Two optimal drawings with equal directed counts and different weighted trees. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
open Shores

def Confusion (k : ℕ) : Prop :=
  ∃ D E : World, Optimal D.A k ∧ Optimal E.A k ∧
    (∀ m, (read D.A m).card=(read E.A m).card) ∧ ¬CommonTree D E

end Estuary

end Hex.Honey.Books
