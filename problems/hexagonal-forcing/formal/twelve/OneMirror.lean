import NoFixedPair
import ParentAxis

/-! Every reflection has at most one invariant region. Even when it can fix a terminal, it cannot fix both sides. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem one_region (hk : 3≤k) (a : Optimal D.A k) (z : p.g.mirror=true)
    (b : p.areaMap i=i) (v : p.areaMap j=j) : j=i := by
  by_contra n
  obtain ⟨t,m,g,w⟩ := p.parent_gate b v n
  obtain ⟨l,u,c,d⟩ := p.parent_area b g
  have y := p.fixed_incident hk a z g v c m u
  rw [y] at d
  exact lt_asymm d w

end Wheel

end Hex.Honey.World
