import TrineW18x4Mode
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
namespace Grow.TrineW18x4
attribute [local instance 2500] Hex.Table.bounded

def group0 : List Pt := [(19,12),(19,13),(20,12),(20,13),(21,13),(22,12)]

theorem core0 : SixMark order mesh.block layout 0 group0 := by
  unfold SixMark
  decide +kernel

def group1 : List Pt := [(12,17),(13,17),(14,15),(14,16),(15,14),(15,15)]

theorem core1 : SixMark order mesh.block layout 81 group1 := by
  unfold SixMark
  decide +kernel

theorem blocked : BorderTest (group0++group1) layout exitAt (19,12) := by
  unfold BorderTest
  decide +kernel

theorem rigid_family (j : ℕ) :
    ∃ A, Optimal A (18+4*j) ∧ ShowsMode A 2 0 4 ∧ Asymmetric A := by
  obtain ⟨D,a,c⟩ := seed.iterate (by decide) (by rw [formula];decide +kernel) j
  have hk : 3≤18+4*j := by omega
  obtain ⟨r,b,z⟩ := c.panel hk a central_region central_size central_contacts
  have p : 0<(D.figures r).D := by rw [b];decide
  have u := D.ordinary_panel trine_tables hk a p z (by decide) (by omega)
  refine ⟨_,a,⟨D,rfl,u⟩,rigid_extension c (by omega) a (by decide) u ?_ blocked⟩
  exact two_traces c hk a u.1 (by decide +kernel) core0
    (by decide +kernel) core1 (by decide)

end Grow.TrineW18x4

end Hex.Honey
