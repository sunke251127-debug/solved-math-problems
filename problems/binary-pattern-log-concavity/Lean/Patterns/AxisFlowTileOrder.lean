import Patterns.AxisFlowPlainOrder

/-!
# Putting the boundary term back into the length order

For the renewal with an optional first slot, the two
diagonal comparisons and the two crossed comparisons have
the same direction. This holds for any nonnegative boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {m : Model Z} {p : ℕ}

theorem boundary_order (h : RegularPairs p m.z) (j : ℕ) :
    Precedes (tiles m p 0 j) (tiles m p 0 (j+1)) := by
  cases j with
  | zero =>
    rw [tiles,tiles]
    exact (show Smooth (parts unitPart 0) from Or.inl rfl).extend (edge_kernel _ m.hb).nn
  | succ j =>
    have hx := plain_smooth h j
    have hy := plain_smooth h (j+1)
    have hi := (plain_pair h m.hz j).1
    rw [boundary_tiling,boundary_tiling]
    apply mix_left _ _ m.hb
    · exact mix_right (plain_pair h m.hz (j+1)).1 (hy.extend unit_kernel.nn) m.hb
    apply mix_right _ (retain hi unit_kernel) m.hb
    rw [unmarked_next]
    exact mix_right (diagonal_order hi hx.nn hy p) (hx.keep (unit_domino p)) m.hz

theorem tile_order (h : RegularPairs p m.z) (c j : ℕ) :
    Precedes (tiles m p c j) (tiles m p c (j+1)) := by
  induction c with
  | zero => exact boundary_order h _
  | succ c ih =>
    rw [← Dimer.extra,← Dimer.extra]
    exact retain ih unit_kernel

theorem adjacent_order (hp : p=2 ∨ p=3) (m : Model Z) (c j : ℕ) :
    Precedes (tiles m p c j) (tiles m p c (j+1)) :=
  tile_order (regular_pairs hp m.hz) c j

end Patterns.Weighted.AxisFlow
