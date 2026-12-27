import ShelfSummary
import Bank7Data

/-! Aggregate facts on the actual list. Each reduction uses the kernel. -/
namespace Hex.Honey.Grow
open Frontier
set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

def rows7 : List (ℕ × ℕ) := [(130176,16),(107520,6),(137216,12),(53760,14),(157584,18),(26880,17),(65088,28),(68608,21),(175104,12),(166144,23)]

theorem summarize7 (v : Witnesses bank7 7 167) : Summary bank7 7 167 rows7 := by
  refine ⟨v,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem limits7 : rows7.length=10 ∧ (26880,17) ∈ rows7 ∧ (175104,12) ∈ rows7 ∧
    (∀ w ∈ rows7, 26880 ≤ w.1 ∧ w.1 ≤ 175104 ∧ 1 ≤ w.2 ∧ w.2 ≤ 28) ∧
    (∃ m ∈ rows7, m.2=28) := by
  decide +kernel

end Hex.Honey.Grow
