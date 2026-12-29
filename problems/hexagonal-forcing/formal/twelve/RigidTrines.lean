import RigidFork9
import RigidFork14
import RigidFork18
import TrineResult

/-! Every feasible nonzero junction mode has an asymmetric realization, including the three exceptional progressions that can also support symmetry. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

theorem rigid_modes (hk : 1≤k) (h : 0<v) :
    (∃ A, Optimal A k ∧ ShowsMode A v n q ∧ Asymmetric A) ↔ JunctionRule k v n q := by
  refine ⟨fun ⟨_,a,t,_⟩ => (junction_exact hk).mp ⟨_,a,t⟩,fun z => ?_⟩
  obtain ⟨A,a,t⟩ := (junction_exact hk).mpr z
  by_cases b : Asymmetric A
  · exact ⟨A,a,t,b⟩
  obtain ⟨m,s,w⟩ := has_motion hk a (shape_triple t h) b
  obtain ⟨rfl,_,x⟩ := necessary hk a h t w
  rcases x with ⟨rfl,rfl,u,l,_⟩|⟨rfl,rfl,u,l,_⟩|⟨rfl,rfl,u,l⟩
  · have e : 9+4*((k-9)/4)=k := by omega
    exact e ▸ Grow.TrineW9x2.rigid_family ((k-9)/4)
  · have e : 14+4*((k-14)/4)=k := by omega
    exact e ▸ Grow.TrineW14x2.rigid_family ((k-14)/4)
  have e : 18+4*((k-18)/4)=k := by omega
  exact e ▸ Grow.TrineW18x4.rigid_family ((k-18)/4)

end Ternary

end Hex.Honey
