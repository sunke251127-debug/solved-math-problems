import OrderedPath
import JointExtra
import Equispectral

/-! Uniform second extremum, reduced to the local chart statements.
The residue and the quotient always refer to k-3. -/
namespace Hex.Honey
open Finset Charge Grow
open scoped Classical
set_option autoImplicit false
variable {k n r : ℕ} {A : Finset Pt}
variable (C : World.HeavyTables) (T : World.DefectTables)
include C T

theorem J_large_of (hk : 7≤k) :
    J k=2^((k-3)%4)*total ((k-3)/4) := by
  obtain ⟨A,a,g⟩ := J_spec (k:=k) (by omega)
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  have u := Charge.J_upper (r:=(k-3)%4) (by omega) ((k-3)/4)
  rw [show 3+(k-3)%4+4*((k-3)/4)=k by omega] at u
  exact le_antisymm u ((D.tree_attains C T hk a).1.trans g.le)

theorem J_mod_of (hr : r<4) (hn : 0<n) :
    J (3+r+4*n)=2^r*total n := by
  rw [J_large_of C T (by omega),show (3+r+4*n-3)%4=r by omega,
    show (3+r+4*n-3)/4=n by omega]

theorem same_joint_of (hk : 7≤k) :
    SameClass k (familyCount ((k-3)%4) ((k-3)/4)) (J k) := by
  have h := same_spectrum (r:=(k-3)%4) (n:=(k-3)/4) (by omega) (by omega)
  rw [show 3+(k-3)%4+4*((k-3)/4)=k by omega] at h
  rw [J_large_of C T hk]
  exact h

namespace World
variable (D : World)

theorem joint_sites_of (hk : 7≤k) (a : Optimal D.A k) :
    JointOptimal D.A k ↔ ∀ i, D.PathSite i := by
  rw [JointOptimal,and_iff_right a,J_large_of C T hk,(D.tree_attains C T hk a).2,
    D.path_sites (by omega) a]

theorem joint_order_of (hk : 7≤k) (w : JointOptimal D.A k) :
    D.OrderedPath ((k-3)/4) :=
  D.ordered_path hk w.1 ((D.joint_sites_of C T hk w.1).mp w)

end World
end Hex.Honey
