import JointRegular
import MinimumCells
import AreaPath

/-! A test for simultaneous optimality that works with any perfect
matching. It determines the two cell shapes and the path order. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i : D.Area} {n : ℕ}

def MinimumPath (n : ℕ) :=
  D.Alternates ∧ D.hubs.card=n ∧ D.MinimumCells ∧
    ∃ b, ∃ L : List D.Area, L.Nodup ∧ L.toFinset=(univ : Finset D.Area) ∧ L.length=2*n+1 ∧ D.Route b L

theorem path_iff (p : 0<n) (z : Optimal D.A (4*n+3)) :
    D.MinimumCells ↔ D.MinimumPath n := by
  refine ⟨?_,fun e => e.2.2.1⟩
  intro a
  obtain ⟨f,h,v⟩ := D.regular p z
  have w := D.start_tree (by omega)
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D.Area by omega)
  obtain ⟨i,m,_,_,t,l⟩ := f.toAlternates.pick_leaf w (by rw [card_univ];omega) r
  obtain ⟨L,g,u,y⟩ := D.trace_line f.toAlternates (fun j => (a j).1)
    w.linked m (D.hue t.val) (by rw [l];simp)
  refine ⟨f.toAlternates,h,a,_,_,g,u,?_,y⟩
  rw [← List.toFinset_card_of_nodup g,u,card_univ,v]

theorem joint_regular (p : 0<n) (z : Optimal D.A (4*n+3)) :
    JointOptimal D.A (4*n+3) ↔ D.MinimumPath n := by
  rw [JointOptimal,and_iff_right z,J_regular p,(D.mass_regular p z).2,D.minimum_cells p z]
  exact D.path_iff p z

end Hex.Honey.World

namespace Hex.Honey
open Finset
variable {A : Finset Pt} {n : ℕ}

theorem joint_path (p : 0<n) :
    JointOptimal A (4*n+3) ↔ Optimal A (4*n+3) ∧
      ∀ D : World, D.A=A → D.MinimumPath n := by
  constructor
  · intro w
    refine ⟨w.1,fun D e => ?_⟩
    subst A
    exact (D.joint_regular p w.1).mp w
  rintro ⟨u,f⟩
  obtain ⟨M,m⟩ := u.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr u.1,m⟩
  exact (D.joint_regular p u).mpr (f _ rfl)

end Hex.Honey
