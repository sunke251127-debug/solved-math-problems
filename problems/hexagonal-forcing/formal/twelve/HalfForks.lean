import AxisProduct
import TrineCore

/-! At an order not congruent to two mod four, a half-turn rules out all ternary joints. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem arity_same (t : D.Gate) : D.numRegion (p.gateMap t)=D.numRegion t := by
  have h (v) : (D.adjacentAreas v).card ≤ (D.adjacentAreas (p.gateMap v)).card :=
    card_le_card_of_injOn p.areaMap
      (fun _ w => D.at_area.mpr (p.port (D.at_area.mp w))) p.area_action.injective.injOn
  have z := h (p.gateMap t)
  rw [p.gate_action t] at z
  rw [← D.area_card,← D.area_card]
  exact le_antisymm z (h t)

theorem even_triples (hk : 3≤k) (a : Optimal D.A k) (c : (!tint p.g.turn)=true) :
    2 ∣ (D.forks 3).card := by
  apply paired_card p.gate_action
  · intro t m
    exact (D.at_fork 3).mpr ((p.arity_same t).trans ((D.at_fork 3).mp m))
  exact fun t _ => p.free_terminals c hk a t

theorem simple_joints (hk : 3≤k) (a : Optimal D.A k)
    (c : (!tint p.g.turn)=true) (o : k%4≠2) : D.Binary := by
  obtain ⟨q,u⟩ := D.has_mode (by omega) a
  have z := D.mode_necessary trine_tables (by omega) a u
  have m := p.even_triples hk a c
  have n : (D.forks 3).card=0 := by unfold JunctionRule at z; omega
  intro t
  rw [D.area_card]
  have l := (D.six_cells hk a.2.2.1 a.2.2.2 t).1
  by_contra! h
  have e : t ∈ D.forks 3 := (D.at_fork 3).mpr (by omega)
  exact (card_ne_zero_of_mem e) n

end Wheel

end Hex.Honey.World
