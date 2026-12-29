import CrestState

/-! Projection to the three terminal arities. Only six pairs of total defect and ternary count can ever occur. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {d v n q : ℕ}

def Residues (k d v : ℕ) :=
  (d=0 ∧ v=0) ∨
  (v=0 ∧ (d=1 ∨ d=2) ∧ 5≤k ∧ (k%4=1 ∨ k%4=2)) ∨
  (v=1 ∧ d=2 ∧ 9≤k ∧ (k%4=1 ∨ k%4=2)) ∨
  (v=1 ∧ d=1 ∧ ((13≤k ∧ k%4=1) ∨ (10≤k ∧ k%4=2))) ∨
  (v=2 ∧ d=2 ∧ 14≤k ∧ k%4=2)

theorem forget_valency (b : CensusRule k v n q) : Residues k (debt q) v := by
  unfold Residues debt
  unfold CensusRule RootChoice JunctionRule at b
  split_ifs at * <;> omega

theorem no_loss (e : Residues k d v) :
    ∃ q, CensusRule k v 0 q ∧ debt q=d := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,d,u,z⟩|⟨rfl,rfl,h,r⟩|⟨rfl,rfl,r⟩|⟨rfl,rfl,h,r⟩
  · exact ⟨0,⟨rfl,Or.inl rfl⟩,rfl⟩
  · rcases d with rfl|rfl
    · exact ⟨5,⟨rfl,Or.inr (.inl ⟨u,z,.inr rfl⟩)⟩,rfl⟩
    exact ⟨2,⟨rfl,Or.inr (.inl ⟨u,z,.inl rfl⟩)⟩,rfl⟩
  · refine ⟨2,?_,rfl⟩
    change JunctionRule k 1 0 2
    unfold JunctionRule
    omega
  · rcases r with r|r
    · refine ⟨5,?_,rfl⟩
      change JunctionRule k 1 0 5
      unfold JunctionRule
      omega
    refine ⟨7,?_,rfl⟩
    change JunctionRule k 1 0 7
    unfold JunctionRule
    omega
  refine ⟨2,?_,rfl⟩
  change JunctionRule k 2 0 2
  unfold JunctionRule
  omega

theorem restrict_residues (b : Residues k d v) :
    v≤d ∧ d≤2 ∧ (d≠0 → 5≤k ∧ (k%4=1 ∨ k%4=2)) ∧
      (v=1 ∧ d=1 → (10≤k ∧ k%4=2) ∨ (13≤k ∧ k%4=1)) ∧
      (v=2 → 14≤k ∧ k%4=2) := by
  unfold Residues at b
  omega

end Grow.Rooms

end Hex.Honey
