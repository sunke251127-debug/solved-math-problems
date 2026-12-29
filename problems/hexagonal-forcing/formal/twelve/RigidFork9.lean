import TrineW9x2Mode
import ForkTraces

/-! An asymmetric family with a certified stationary set of six-cell rooms. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Frontier Ternary
namespace Grow.TrineW9x2
attribute [local instance 2500] Hex.Table.bounded

def group0 : List Pt := [(5,15),(5,16),(5,17),(5,18),(6,14),(6,18)]

theorem core0 : SixMark order mesh.block layout 38 group0 := by
  unfold SixMark
  decide +kernel

theorem blocked : BorderTest group0 layout exitAt (5,15) := by
  unfold BorderTest
  decide +kernel

theorem rigid_family (j : ℕ) :
    ∃ A, Optimal A (9+4*j) ∧ ShowsMode A 1 0 2 ∧ Asymmetric A := by
  obtain ⟨D,a,c⟩ := seed.iterate (by decide) (by rw [formula];decide +kernel) j
  have hk : 3≤9+4*j := by omega
  obtain ⟨r,b,z⟩ := c.panel hk a central_region central_size central_contacts
  have p : 0<(D.figures r).D := by rw [b];decide
  have u := D.ordinary_panel trine_tables hk a p z (by decide) (by omega)
  refine ⟨_,a,⟨D,rfl,u⟩,rigid_extension c (by omega) a (by decide) u ?_ blocked⟩
  exact one_trace c hk a u.1 (by decide +kernel) core0

end Grow.TrineW9x2

end Hex.Honey
