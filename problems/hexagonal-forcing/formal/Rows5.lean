import ShelfSummary
import Bank5Data

/-! Aggregate facts on the actual list. Each reduction uses the kernel. -/
namespace Hex.Honey.Grow
open Frontier
set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

def rows5 : List (ℕ × ℕ) := [(2736,1),(7644,1),(3768,1),(1024,1),(920,1),(2744,1),(832,1),(2112,1),(336,1),(1680,1),(1980,1),(1856,1),(512,4),(720,1),(1312,1),(256,4),(416,3),(960,1),(776,1),(576,2),(4832,4),(6176,6),(5836,7),(3312,2),(4240,3),(3990,3),(3200,4),(3856,7),(2416,7),(1656,3),(4096,6),(1600,7),(2080,24),(2516,42),(1040,42),(2656,36)]

theorem summarize5 (v : Witnesses bank5 5 232) : Summary bank5 5 232 rows5 := by
  refine ⟨v,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem limits5 : rows5.length=36 ∧ (256,4) ∈ rows5 ∧ (7644,1) ∈ rows5 ∧
    (∀ w ∈ rows5, 256 ≤ w.1 ∧ w.1 ≤ 7644 ∧ 1 ≤ w.2 ∧ w.2 ≤ 42) ∧
    (∃ m ∈ rows5, m.2=42) := by
  decide +kernel

end Hex.Honey.Grow
