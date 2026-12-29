import JointRange

/-! The earliest realizable order of every joint signature, including asymmetric examples and both kinds of half-turn. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {a : Signature}

def debut (a : Signature) : ℕ :=
  ((List.range' 1 18).find? (fun k => decide (a∈pairsAt k))).getD 0

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 512

theorem debut_valid : ∀ a ∈ catalogue,
    1≤debut a ∧ debut a≤18 ∧ a∈pairsAt (debut a) := by decide +kernel

theorem debut_lower : ∀ k ∈ Icc 1 18, ∀ a ∈ pairsAt k, debut a≤k := by decide +kernel

theorem debut_min (u : 1≤k) (t : a∈pairsAt k) : debut a≤k := by
  by_cases h : k≤18
  · exact debut_lower _ (mem_Icc.mpr ⟨u,h⟩) _ t
  exact (debut_valid _ (catalogue_all u t)).2.1.trans (by omega)

theorem debut_histogram :
    ((List.range' 1 18).map fun k => (catalogue.filter fun a => debut a=k).card) =
      [1,1,3,3,1,1,0,0,2,3,0,0,1,4,0,0,0,3] := by decide +kernel

theorem debut_sum : (∑ a ∈ catalogue, sizeFormula (debut a))=1712 := by decide +kernel

end Ternary

end Hex.Honey
