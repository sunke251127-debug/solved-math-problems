import DeltaBook

/-! Mass on the region side of a cut. A branch of mass 22 at a three-way terminal cannot have a negative incidence. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem flat_minimum (d : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (e : i≠r) :
    13≤D.massAt i ∧ (i ∈ D.hubs → D.massAt i=13) := by
  obtain ⟨u,q⟩ := D.flat_away d a p e
  have v := D.chamber_mass d a i
  rw [demand,← D.fee_cast d a] at v
  refine ⟨by omega,fun h => ?_⟩
  have := (D.atHub.mp h).1
  omega

theorem outside_minimum (d : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (e : i≠r)
    (l : r ∈ D.adjacentAreas t) (m : i ∈ D.adjacentAreas t) :
    D.breadth t i+13≤D.A.card ∧
      (D.breadth t i+22=D.A.card → D.debit i t≠2) := by
  obtain ⟨U,c⟩ := D.cutAreas_ok m
  have y : r ∈ D.cutAreas t i :=
    ((c.2.2 r t (D.at_area.mp l)).mp c.1).resolve_right (fun w => e w.1.symm)
  obtain ⟨z,w⟩ := D.flat_minimum d a p e
  have g := sum_le_sum_of_subset (f:=D.massAt) (subset_univ (insert i (D.cutAreas t i)))
  rw [sum_insert c.2.1,D.total_massAt d a] at g
  unfold breadth
  refine ⟨by omega,fun v f => ?_⟩
  have o : (i,t) ∈ D.losses := D.loss_iff.mpr ⟨m,by unfold debit at f;omega⟩
  have h := w (D.loss_hub trine_tables d a p o).2.2.2.1
  have all : insert i (D.cutAreas t i)=univ := by
    apply eq_univ_of_forall
    intro j
    by_contra b
    have n : j≠r := fun s => b (mem_insert_of_mem (show j ∈ D.cutAreas t i by rwa [s]))
    have r₁ := (D.flat_minimum d a p n).1
    have r₂ := sum_le_sum_of_subset (f:=D.massAt)
      (subset_univ (insert j (insert i (D.cutAreas t i))))
    rw [sum_insert b,sum_insert c.2.1,D.total_massAt d a] at r₂
    omega
  have j := D.total_massAt d a
  rw [← all,sum_insert c.2.1] at j
  omega

end World
end Hex.Honey
