import GateCover
import SlimB
import SlimC
import BankSlim

/-! All 125 representatives of the first mass in the multi-region
case. The coverage rule below already applies without the solo test. -/
namespace Hex.Honey
open Finset Grow Frontier
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem slim_tests : SlimTests := ⟨SlimBpass,SlimCpass,bankSlim_ok⟩

theorem World.multi_threshold (D : World) (a : Optimal D.A 6)
    (n : Fintype.card D.Area≠1) :
    2080 ≤ (maxima D.A).card ∧
    ((maxima D.A).card=2080 ↔ D.SlimHub) ∧
    (D.SlimHub ↔ Within (stock bankSlim) D.A) ∧
    (D.SlimHub → ∀ j, frequency D.A j=Poly.atD slimPoly j) := by
  have p := D.multi_floor a n
  have z := D.slim_cover slim_tests a
  exact ⟨p.1,p.2,⟨z,fun w => p.2.mp (slim_mass_bins bankSlim_ok w).2.1⟩,
    fun w => (slim_mass_bins bankSlim_ok (z w)).2.2⟩

theorem Grow.early_checked : Witnesses earlySix 6 194 := early_valid bankSlim_ok

end Hex.Honey
