import SoleMargin

/-! One root stamp is small. The other two include the positive fee. Their parities remember the port debits. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem cut_stamp (d : 3≤k) (a : Optimal D.A k) (m : i ∈ D.adjacentAreas t) :
    (((8*D.breadth t i)%35:ℕ):ℤ)=D.debit i t+2*(∑ j ∈ D.cutAreas t i, D.fee j : ℕ) ∧
    (8*D.breadth t i)%35≤2*((k-3)%4)+1 := by
  obtain ⟨U,c⟩ := D.cutAreas_ok m
  have h := D.stamp_identity d a m c
  rw [D.section_volume d a m c,stamp,Nat.add_sub_cancel] at h
  exact h

theorem root_stamp (d : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (v : t ∈ D.forks 3) (m : r ∈ D.adjacentAreas t) :
    ((k-3)%4=2 → (8*D.breadth t r)%35=0) ∧
    (8*D.breadth t r)%35≤2 ∧
    ((8*D.breadth t r)%35=2 → D.debit r t=0) := by
  obtain ⟨U,c⟩ := D.cutAreas_ok m
  have bound : D.fee r+(∑ j ∈ D.cutAreas t r, D.fee j)≤(k-3)%4 := by
    rw [← D.sum_fee d a,← sum_insert c.2.1]
    exact sum_le_sum_of_subset (subset_univ _)
  have q := D.root_cost d a p
  have h := (D.cut_stamp d a m).1
  have b := (D.debit_fee d a m).1
  have j := D.root_nonnegative trine_tables d a p m
  by_cases g : D.fee r=2
  · have f := (D.light_root trine_tables d a p g v).1
    unfold debit at *
    omega
  unfold debit at *
  omega

theorem side_stamp (d : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (l : r ∈ D.adjacentAreas t) (e : i≠r) (m : i ∈ D.adjacentAreas t) :
    4≤(8*D.breadth t i)%35 ∧ (8*D.breadth t i)%35≤2*((k-3)%4)+1 ∧
    (D.breadth t i+22=D.A.card → (8*D.breadth t i)%35=6 → D.debit i t=0) := by
  obtain ⟨U,c⟩ := D.cutAreas_ok m
  have y : r ∈ D.cutAreas t i :=
    ((c.2.2 r t (D.at_area.mp l)).mp c.1).resolve_right (fun w => e w.1.symm)
  have b := single_le_sum (f:=D.fee) (fun _ _ => Nat.zero_le _) y
  have z := D.root_cost d a p
  have h := D.cut_stamp d a m
  have u := D.debit_fee d a m
  exact ⟨by omega,h.2,fun g _ => by have := (D.outside_minimum d a p e l m).2 g;omega⟩

end World
end Hex.Honey
