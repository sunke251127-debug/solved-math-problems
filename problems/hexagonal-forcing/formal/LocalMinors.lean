import MinorTest
import CellWidth

/-! Branches for a triangle, a tetrahedron, and an octahedron. -/
namespace Hex.Honey.LocalMinors
open Finset

def ring : Fin 3 → List V := fun i => match i.val with
  | 0 => [B (0,0), W (-1,1)]
  | 1 => [B (-1,0), W (-1,0)]
  | _ => [B (0,-1), W (0,0)]

def triple : Fin 4 → List V := fun i => match i.val with
  | 0 => [B (0,0)]
  | 1 => [W (-1,1), B (-1,0), W (-1,0), B (0,-1)]
  | 2 => [W (0,0), B (1,-1), W (1,0), B (1,0)]
  | _ => [W (0,1), B (0,1), W (-1,2), B (-1,1)]

def wheel : Fin 6 → List V := fun i => match i.val with
  | 0 => [B (0,0), W (-1,1)]
  | 1 => [B (-1,0), W (-1,0)]
  | 2 => [B (0,-1), W (0,0)]
  | 3 => [B (-1,1), W (-2,2), B (-2,1), W (-2,1), B (-2,0), W (-2,0)]
  | 4 => [B (-1,-1), W (-1,-1), B (0,-2), W (0,-1), B (1,-2), W (1,-1)]
  | _ => [B (1,-1), W (1,0), B (1,0), W (0,1), B (0,1), W (-1,2)]


def rosette (p : Pt) := insert p (nbr p)

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

theorem width_ring : 2 ≤ treewidth {0} :=
  Net.model_bound (has_treewidth _) ring (by decide +kernel)

theorem width_triple : 3 ≤ treewidth (adj3 0 0) :=
  Net.model_bound (has_treewidth _) triple (by decide +kernel)

theorem width_wheel : 4 ≤ treewidth (rosette 0) :=
  Net.model_bound (has_treewidth _) wheel (by decide +kernel)

end Hex.Honey.LocalMinors
