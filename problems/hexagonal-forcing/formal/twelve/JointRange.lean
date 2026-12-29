import JointReduce
import JointPool

/-! The first order by which every signature has appeared. All orders in the library are positive. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {j r : ℕ} {b e : Bool} {z : Signature}

theorem catalogue_all (hk : 1≤k) : pairsAt k ⊆ catalogue := by
  rw [sample_eq k]
  exact enough_orders _ (sample_bounds hk)

theorem library_mono (h : j≤k) : library j ⊆ library k := by
  intro z a
  obtain ⟨i,v,w⟩ := mem_biUnion.mp a
  obtain ⟨l,u⟩ := mem_Icc.mp v
  exact mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨l,u.trans h⟩,w⟩

theorem in_catalogue : z ∈ catalogue ↔ ∃ k, 1≤k ∧ z ∈ pairsAt k := by
  constructor
  · intro h
    obtain ⟨k,b,u⟩ := mem_biUnion.mp h
    exact ⟨k,(mem_Icc.mp b).1,u⟩
  rintro ⟨k,h,a⟩
  exact catalogue_all h a

theorem catalogue_iff :
    ((v,n,q),(r,b,s,e)) ∈ catalogue ↔ ∃ k, 1≤k ∧ Joint k v n q r b s e := by
  rw [in_catalogue]
  exact exists_congr (fun i => and_congr_right (fun a => pairs_iff a))

theorem catalogue_complete (k : ℕ) : library k=catalogue ↔ 18≤k := by
  constructor
  · intro u
    by_contra! h
    have x := card_le_card (library_mono (j:=k) (k:=17) (by omega))
    rw [u,catalogue_size,before_eighteen] at x
    omega
  intro h
  refine Subset.antisymm ?_ (library_mono h)
  intro w a
  obtain ⟨i,b,u⟩ := mem_biUnion.mp a
  exact catalogue_all (mem_Icc.mp b).1 u

end Ternary

end Hex.Honey
