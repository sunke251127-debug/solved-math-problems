import DeltaTally

/-! In the two-gate case the positive region pays three units. The unique reading at each gate facing that region has residue 0 or 1. Both remaining readings have residue 6 or 7. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
variable {r : D.Area}

theorem center_mark (hk : 3≤k) (a : Optimal D.A k)
    (f : D.fee r=3) (h : r ∈ D.adjacentAreas t) :
    (((8*D.breadth t r)%35:ℕ):ℤ)=1-D.valence r t := by
  obtain ⟨U,c⟩ := D.cutAreas_ok h
  have b : D.fee r+(∑ j ∈ D.cutAreas t r, D.fee j)≤(k-3)%4 := by
    rw [← D.sum_fee hk a,← sum_insert c.2.1]
    exact sum_le_sum_of_subset (subset_univ _)
  have e := (D.stamp_identity hk a h c).1
  rw [D.section_volume hk a h c,stamp,Nat.add_sub_cancel,debit] at e
  unfold breadth
  omega

theorem outer_mark (hk : 3≤k) (a : Optimal D.A k)
    (f : D.fee r=3) (h : r ∈ D.adjacentAreas t)
    (n : i≠r) (m : i ∈ D.adjacentAreas t) :
    (8*D.breadth t i)%35=6 ∨ (8*D.breadth t i)%35=7 := by
  obtain ⟨U,c⟩ := D.cutAreas_ok m
  have y : r ∈ D.cutAreas t i :=
    ((c.2.2 r t (D.at_area.mp h)).mp c.1).resolve_right (fun w => n w.1.symm)
  have b := single_le_sum (f:=D.fee) (fun _ _ => Nat.zero_le _) y
  have e := D.stamp_identity hk a m c
  rw [D.section_volume hk a m c,stamp,Nat.add_sub_cancel] at e
  have x := (D.debit_fee hk a m).1
  unfold breadth
  omega

theorem fork_form (hk : 3≤k) (a : Optimal D.A k) (f : D.fee r=3)
    (v : t ∈ D.forks 3) (h : r ∈ D.adjacentAreas t) :
    ∃ x y, D.widths t={D.breadth t r,x,y} ∧
      ((8*x)%35=6 ∨ (8*x)%35=7) ∧ ((8*y)%35=6 ∨ (8*y)%35=7) := by
  have e : ((D.adjacentAreas t).erase r).card=2 := by
    rw [card_erase_of_mem h,D.area_card,(D.at_fork 3).mp v]
  obtain ⟨i,j,n,c⟩ := card_eq_two.mp e
  have b := mem_erase.mp (show i ∈ (D.adjacentAreas t).erase r by rw [c];simp)
  have d := mem_erase.mp (show j ∈ (D.adjacentAreas t).erase r by rw [c];simp)
  refine ⟨D.breadth t i,D.breadth t j,?_,D.outer_mark hk a f h b.1 b.2,D.outer_mark hk a f h d.1 d.2⟩
  have eq : D.adjacentAreas t={r,i,j} := by rw [← c,insert_erase h]
  rw [widths,eq]
  simp only [insert_val_of_notMem (show r ∉ ({i,j} : Finset D.Area) by simp [Ne.symm b.1,Ne.symm d.1]),
      insert_val_of_notMem (show i ∉ ({j} : Finset D.Area) by simp [n]),singleton_val,Multiset.map_cons]
  rfl

end World
end Hex.Honey
