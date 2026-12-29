import TrineList

/-! A finite catalogue of simultaneous profiles. Its size at 17 and 18 and its coverage at four orders are kernel computations. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

def library (k : ℕ) : Finset Signature := (Icc 1 k).biUnion pairsAt

def catalogue := library 18

set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

theorem catalogue_size : catalogue.card=23 := by decide +kernel

theorem before_eighteen : (library 17).card=20 := by decide +kernel

theorem enough_orders : ∀ k ∈ Icc 1 62, pairsAt k ⊆ catalogue := by
  decide +kernel

theorem four_tables : catalogue ⊆
    pairsAt 1 ∪ pairsAt 9 ∪ pairsAt 34 ∪ pairsAt 30 := by decide +kernel

theorem low_tables : catalogue ⊆
    pairsAt 1 ∪ pairsAt 6 ∪ pairsAt 9 ∪ pairsAt 14 ∪ pairsAt 18 := by decide +kernel

end Ternary

end Hex.Honey
