import PinnedPort
import MatchedCharts
import Sextet
import KeepSource

/-! Odd joint degree at a six-cell region forbids both colour exchange and reflection. A fixed neutral six-port centre also constrains the parity of the order. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem four_spokes (hk : 3≤k) (a : Optimal D.A k) (v : p.areaMap i=i)
    (q : (D.figures i).q=4) (d : (D.figures i).D=2)
    (m : p.g.mirror=true ∨ (!tint p.g.turn)=true) :
    (D.joint i).card%2=0 := by
  by_contra! h
  obtain ⟨t,b,u⟩ := p.fixed_joint v (by omega)
  have c : (!tint p.g.turn)=false :=
    Bool.eq_false_iff.mpr (fun w => p.free_terminals w hk a t u)
  have g := m.resolve_right (by rw [c];decide)
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at z
  have f := D.matched_loose hk a q (by omega) (by decide) loose2 gridRun4
  exact no_pin_four f (p.pin_of_port hk a g c v u (D.at_joint.mp b).1)

theorem six_parity (hk : 3≤k) (a : Optimal D.A k) (v : p.areaMap i=i)
    (q : (D.figures i).q=6) (d : (D.figures i).D=0)
    (z : p.g.mirror=true) (c : (!tint p.g.turn)=false) : k%2=1 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have r := p.outside_even hk a z c v
  rw [D.six_split (D.separated (by omega) l) (D.optimal_compact hk a i) q d true] at r
  omega

end Wheel

end Hex.Honey.World
