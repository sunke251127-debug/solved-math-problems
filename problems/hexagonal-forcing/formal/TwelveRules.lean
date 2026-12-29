import Pool11
import Pool12
import Pool13
import Growth10
import SingleSeat
import SixReduction

/-! A single-region system of order six has twelve contacts.
Three more growth steps from level ten suffice to find its body. -/
namespace Hex.Honey.Grow
open Finset
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

theorem twelve_rules (x : OnStock (Ready pool11) pool10)
    (y : OnStock (Ready pool12) pool11)
    (z : OnStock (Ready pool13) pool12)
    (b : OnStock (Screen (stock bank6) 6) pool13) : SingleSix := by
  have v : Level 11 pool11 := advance level10 (by decide) x
  have w : Level 12 pool12 := advance v (by decide) y
  have t : Level 13 pool13 := advance w (by decide) z
  intro D a n
  obtain ⟨i⟩ := D.area_non (k:=6) (by decide) (a.2.2.1 ▸ D.firm (witness_iff D.A))
  exact D.lonely_cover (k:=6) (i:=i) (by decide) (by decide) a
    (D.lonely_degree (by decide) a.2.2.1 a.2.2.2 n i) t b

end Hex.Honey.Grow
