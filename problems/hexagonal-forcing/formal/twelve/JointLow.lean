import JointCover

/-! The trade-off between the number of selected orders and the largest allowed order. A complete collection is possible already at order eighteen. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {S : Finset ℕ} {m : ℕ}

def Under (m : ℕ) (S : Finset ℕ) := S ⊆ Icc 1 m ∧ collected S=catalogue

theorem lower_choices (p : Under m S) :
    18≤m ∧ 4≤S.card ∧ (m<30 → 5≤S.card) := by
  have h : PositiveOrders S := fun _ u => (mem_Icc.mp (p.1 u)).1
  have a := minimum_orders h p.2
  have b : library m=catalogue := by
    apply Subset.antisymm
    · intro x t
      obtain ⟨i,u,w⟩ := mem_biUnion.mp t
      exact catalogue_all (mem_Icc.mp u).1 w
    intro x t
    rw [← p.2] at t
    obtain ⟨i,u,w⟩ := collect_iff.mp t
    exact mem_biUnion.mpr ⟨i,p.1 u,w⟩
  refine ⟨(catalogue_complete m).mp b,a,?_⟩
  intro u
  by_contra! d
  obtain ⟨z,t,v⟩ := economical_peak h (by omega) p.2
  exact (not_le.mpr u) (v.trans (mem_Icc.mp (p.1 t)).2)

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem low_five : collected {1,3,9,14,18}=catalogue := by decide +kernel

theorem budget_iff : (∃ S, Under m S ∧ S.card≤k) ↔
    (18≤m ∧ 5≤k) ∨ (30≤m ∧ 4≤k) := by
  constructor
  · rintro ⟨S,p,u⟩
    have t := lower_choices p
    omega
  rintro (⟨a,b⟩|⟨a,b⟩)
  · refine ⟨{1,3,9,14,18},⟨?_,low_five⟩,le_trans (by decide) b⟩
    intro i t
    simp only [mem_insert,mem_singleton] at t
    rw [mem_Icc]
    omega
  refine ⟨{1,9,18,30},⟨?_,smallest_four⟩,le_trans (by decide) b⟩
  intro i t
  simp only [mem_insert,mem_singleton] at t
  rw [mem_Icc]
  omega

end Ternary

end Hex.Honey
