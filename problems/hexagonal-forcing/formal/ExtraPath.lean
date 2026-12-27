import JointExtra
import ExtraCells

/-! A matching-independent criterion for the second minimum on
optimal systems with one unit of slack. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A : Finset Pt} {n : ℕ}

namespace World
variable (D : World) {r : D.Area}

theorem joint_extra (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    JointOptimal D.A (4*n+4) ↔ D.ExtraPath n r := by
  rw [JointOptimal,and_iff_right a,J_extra,(D.one_mass p a g).2,D.extra_cells p a g]
  exact D.extra_path_iff p a g

theorem joint_extra_iff (p : 0<n) (a : Optimal D.A (4*n+4)) :
    JointOptimal D.A (4*n+4) ↔ ∃! r, D.gap r=1 ∧ D.ExtraPath n r := by
  obtain ⟨r,g,y⟩ := D.unique_gap a
  refine ⟨fun m => ⟨r,⟨g,(D.joint_extra p a g).mp m⟩,fun i w => y _ w.1⟩,?_⟩
  rintro ⟨u,⟨v,h⟩,_⟩
  exact (D.joint_extra p a v).mpr h

end World

theorem joint_extra_path (p : 0<n) :
    JointOptimal A (4*n+4) ↔ Optimal A (4*n+4) ∧
      ∀ D : World, D.A=A → ∃! r, D.gap r=1 ∧ D.ExtraPath n r := by
  constructor
  · intro w
    refine ⟨w.1,fun D e => ?_⟩
    subst A
    exact (D.joint_extra_iff p w.1).mp w
  rintro ⟨u,f⟩
  obtain ⟨M,m⟩ := u.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr u.1,m⟩
  exact (D.joint_extra_iff p u).mpr (f _ rfl)

end Hex.Honey
