import JointKeys

/-! The two order classes that can jointly exhaust all seventeen ordinary labels. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

set_option maxHeartbeats 14000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 720

theorem two_supply : spare ⊆ pairsAt 34 ∪ pairsAt 30 := by decide +kernel

theorem supply_table : ∀ i ∈ Finset.Icc (1:ℕ) 62,
    (role i=2 → i%16=2 → pairsAt 34 ⊆ pairsAt i) ∧
    (role i=3 → i%24=6 → pairsAt 30 ⊆ pairsAt i) := by
  decide +kernel

theorem supply_edge (h : 18≤k) (z : k%16=2) : pairsAt 34 ⊆ pairsAt k := by
  have u := sample_mod k
  have y := (supply_table _ (sample_bounds (by omega : 1≤k))).1
  rw [sample_role] at y
  rw [sample_eq k]
  exact y ((role_spec k).2.2.1.mpr (by omega)) (by omega)

theorem supply_triple (h : 30≤k) (z : k%24=6) : pairsAt 30 ⊆ pairsAt k := by
  have u := sample_mod k
  have y := (supply_table _ (sample_bounds (by omega : 1≤k))).2
  rw [sample_role] at y
  rw [sample_eq k]
  exact y ((role_spec k).2.2.2.1.mpr (by omega)) (by omega)

end Ternary

end Hex.Honey
