import DeltaWidths

/-! A second conservation law, at each area. Every other area belongs to precisely one of the outgoing cuts. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
variable {r : D.Area} {s : D.Gate}

theorem compass_row (_v : t ∈ D.split.neighbors i) (j : D.Area) :
    (∑ x ∈ D.split.neighbors i, if j ∈ D.cutAreas x i then (1:ℤ) else 0)=
      if j=i then 0 else 1 := by
  let u : D.Gate := ⟨D.route j t.val,D.route_top j t.property⟩
  have g : u ∈ D.split.neighbors j := (D.near j u).mp (D.route_site j t.val)
  have b := D.beacon_row u i
  rw [sum_congr rfl (fun x h => D.compass (D.at_area.mpr h) g),sum_add_distrib] at b
  by_cases e : j=i
  · subst j
    simp [g] at b
    simpa using b
  simp [e] at b ⊢
  exact b

theorem breadth_row (hk : 3≤k) (a : Optimal D.A k) (v : t ∈ D.split.neighbors i) :
    (∑ x ∈ D.split.neighbors i, D.breadth x i)+D.massAt i=D.A.card := by
  have h (x : D.Gate) : (D.breadth x i:ℤ)=
      ∑ j, (D.massAt j:ℤ)*(if j ∈ D.cutAreas x i then 1 else 0) := by
    simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
      univ_inter,breadth,Nat.cast_sum]
  have e : (∑ x ∈ D.split.neighbors i, (D.breadth x i:ℤ))=
      (D.A.card:ℤ)-D.massAt i := by
    simp_rw [h]
    rw [sum_comm]
    simp_rw [← mul_sum,D.compass_row v]
    have f (j : D.Area) :
        (D.massAt j:ℤ)*(if j=i then 0 else 1)=
          (D.massAt j:ℤ)-(if j=i then D.massAt j else 0:ℤ) := by
      split <;> simp
    simp_rw [f]
    rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ i),← Nat.cast_sum,D.total_massAt hk a]
  rw [← Nat.cast_sum] at e
  omega

theorem breadth_pair (hk : 3≤k) (a : Optimal D.A k) (f : r ∈ D.adjacentAreas t)
    (g : r ∈ D.adjacentAreas s) (b : t≠s) :
    D.breadth t r+D.breadth s r+D.massAt r ≤ D.A.card ∧
    ((D.figures r).q=2 → D.breadth t r+D.breadth s r+D.massAt r=D.A.card) := by
  have c := D.at_area.mp f
  have e := D.breadth_row hk a c
  have p : ({t,s} : Finset D.Gate) ⊆ D.split.neighbors r :=
    insert_subset c (singleton_subset_iff.mpr (D.at_area.mp g))
  have v := sum_le_sum_of_subset (f:=fun x => D.breadth x r) p
  rw [sum_pair b] at v
  refine ⟨(Nat.add_le_add_right v _).trans_eq e, fun q => ?_⟩
  have n : (D.split.neighbors r).card=2 := q
  have y := eq_of_subset_of_card_le p (by simp [b,n])
  rwa [← y,sum_pair b] at e

theorem core_mass (hk : 3≤k) (a : Optimal D.A k)
    (z : (D.figures r).D=2) :
    2*D.massAt r+8=9*(D.figures r).q := by
  have w := D.chamber_mass hk a r
  rw [demand,← D.fee_cast hk a] at w
  omega

end World
end Hex.Honey
