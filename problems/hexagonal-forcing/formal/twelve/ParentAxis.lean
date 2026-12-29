import WheelLaw
import TreeHeight

/-! The predecessor of an invariant region or terminal is invariant. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 160000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)
open Partition

theorem parent_area (b : p.areaMap i=i) (u : p.gateMap t=t) :
    ∃ j, t ∈ D.split.neighbors j ∧ p.areaMap j=j ∧
      distanceAt D.split.incidences i (.inl j) < distanceAt D.split.incidences i (.inr t) := by
  obtain ⟨j,m,f,d⟩ := Partition.to_left (t:=t) (E:=D.split.incidences) (i:=i) (f:=p.areaMap) (g:=p.gateMap)
    D.split.connected.conn (edge_count (D:=D)) (fun e a => (p.transport e a).1) b u
  exact ⟨j,(D.split.at_i j t).mpr ((D.split.inc (j,t)).mp m),f,d⟩

theorem parent_gate (b : p.areaMap i=i) (v : p.areaMap j=j) (n : j≠i) :
    ∃ t, t ∈ D.split.neighbors j ∧ p.gateMap t=t ∧
      distanceAt D.split.incidences i (.inr t) < distanceAt D.split.incidences i (.inl j) := by
  obtain ⟨t,m,f,d⟩ := Partition.to_right (j:=j) (E:=D.split.incidences) (i:=i) (f:=p.areaMap) (g:=p.gateMap)
    D.split.connected.conn (edge_count (D:=D)) (fun e a => (p.transport e a).1) b v n
  exact ⟨t,(D.split.at_i j t).mpr ((D.split.inc (j,t)).mp m),f,d⟩

end Wheel

end Hex.Honey.World
