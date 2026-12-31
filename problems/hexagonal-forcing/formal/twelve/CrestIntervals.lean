import CrestCount

/-! Two integer intervals with no omissions. Both projections give counts of actual terminal components of actual optimal hexagonal systems. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {i j v : ℕ}

def rise (k : ℕ) := if 5≤k ∧ (k%4=1 ∨ k%4=2) then 2 else 0

def fall (k : ℕ) := if 14≤k ∧ k%4=2 then 2
  else if (10≤k ∧ k%4=2) ∨ (13≤k ∧ k%4=1) then 1 else 0

theorem private_iff (hk : 3≤k) :
    (∃ D : World, Optimal D.A k ∧ (D.forks 1).card=i) ↔
    i+2*((k-3)/4)≤2*k ∧ 2*k≤ i+2*((k-3)/4)+rise k := by
  constructor
  · rintro ⟨D,a,rfl⟩
    obtain ⟨d,p,y,_⟩ := observed hk a
    have := restrict_residues p
    unfold rise
    split <;> omega
  rintro ⟨l,h⟩
  let d := 2*k-(i+2*((k-3)/4))
  have y : Residues k d 0 := by
    unfold d Residues
    unfold rise at h
    split at h <;> omega
  have e : ArityRule k i (2*((k-3)/4)+d) 0 := ⟨d,y,by unfold d;omega,rfl⟩
  obtain ⟨D,a,r,_,_⟩ := (arity_iff hk).mpr e
  exact ⟨D,a,r⟩

theorem binary_choice
    (l : j≤2*((k-3)/4)+rise k) (r : 2*((k-3)/4)≤j+fall k) :
    ∃ d v, Residues k d v ∧ j+2*v=2*((k-3)/4)+d := by
  by_cases h : 2*((k-3)/4)≤j
  · refine ⟨j-2*((k-3)/4),0,?_,by omega⟩
    unfold Residues
    unfold rise at l
    split at l <;> omega
  by_cases y : j+1=2*((k-3)/4)
  · refine ⟨1,1,?_,by omega⟩
    unfold Residues
    unfold fall at r
    split_ifs at r <;> omega
  unfold fall at r
  refine ⟨2,2,?_,?_⟩
  · unfold Residues
    split_ifs at r <;> omega
  split_ifs at r <;> omega

theorem binary_iff (hk : 3≤k) :
    (∃ D : World, Optimal D.A k ∧ (D.forks 2).card=j) ↔
    j≤2*((k-3)/4)+rise k ∧ 2*((k-3)/4)≤j+fall k := by
  constructor
  · rintro ⟨D,a,rfl⟩
    obtain ⟨d,p,_,y⟩ := observed hk a
    have := restrict_residues p
    unfold rise fall
    split_ifs <;> omega
  rintro ⟨l,h⟩
  obtain ⟨d,v,w,e⟩ := binary_choice (k:=k) l h
  have y : ArityRule k (2*k+v-(2*((k-3)/4)+d)) j v :=
    ⟨d,w,by have := restrict_residues w;omega,e⟩
  obtain ⟨D,a,_,g,_⟩ := (arity_iff hk).mpr y
  exact ⟨D,a,g⟩

end Grow.Rooms

end Hex.Honey
