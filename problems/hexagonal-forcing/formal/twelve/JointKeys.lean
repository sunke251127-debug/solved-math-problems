import JointRange

/-! The six special labels are exclusive to four disjoint order classes. Class 4 receives no special label. -/
namespace Hex.Honey
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

def role (k : ℕ) : ℕ :=
  if k=1 then 0 else if 9≤k ∧ k%8=1 then 1 else
  if 18≤k ∧ k%8=2 then 2 else if 14≤k ∧ k%8=6 then 3 else 4

theorem role_spec (k : ℕ) :
    (role k=0 ↔ k=1) ∧ (role k=1 ↔ 9≤k ∧ k%8=1) ∧
    (role k=2 ↔ 18≤k ∧ k%8=2) ∧ (role k=3 ↔ 14≤k ∧ k%8=6) ∧ role k<5 := by
  unfold role
  split_ifs <;> simp <;> omega

theorem sample_role (k : ℕ) : role (sample k)=role k := by
  have m := role_spec (sample k)
  have t := role_spec k
  by_cases u : k≤62
  · rw [sample,if_pos u]
  have l := sample_large (not_le.mp u)
  have v := (sample_mod k).1
  omega

def extra (i : ℕ) : Finset Signature :=
  if i=0 then {((0,0,0),(6,true,true,false))}
  else if i=1 then {((1,0,2),(1,true,true,false))}
  else if i=2 then {((2,0,4),(2,false,false,true)), ((2,0,4),(1,true,false,false))}
  else if i=3 then {((2,0,2),(2,false,false,false)), ((2,0,2),(1,true,false,false))}
  else ∅

def spare : Finset Signature := catalogue \ ((range 4).biUnion extra)

def ceilingSet (T : Finset ℕ) := spare ∪ T.biUnion extra

def dihedralE : Signature := ((0,0,0),(2,true,true,true))
def dihedralT : Signature := ((0,0,0),(3,true,false,false))

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 720

theorem spare_size : spare.card=17 ∧ dihedralE∈spare ∧ dihedralT∈spare := by
  decide +kernel

theorem cost_bound : ∀ T ∈ (range 5).powerset, (ceilingSet T).card ≤ T.card+19 ∧
    ((ceilingSet T).card = T.card+19 ↔ 2∈T ∧ 3∈T ∧ 4∉T) := by decide +kernel

theorem role_table : ∀ i ∈ Finset.Icc (1:ℕ) 62,
    (extra (role i) ⊆ pairsAt i) ∧ (pairsAt i ⊆ spare ∪ extra (role i)) := by
  decide +kernel

theorem double_table : ∀ i ∈ Finset.Icc (1:ℕ) 62,
    (dihedralE ∈ pairsAt i → role i ≠ 4 → role i=2 ∧ i%16=2) ∧
    (dihedralT ∈ pairsAt i → role i ≠ 4 → role i=3 ∧ i%24=6) := by
  decide +kernel

end Ternary

end Hex.Honey
