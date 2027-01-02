import TideTwo
import TideRank

/-! For one gate, the area sets on the opposite sides of its cuts partition the areas. This is proved by counting projections, without a rooted presentation. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
noncomputable def cutAreas (t : D.Gate) (i : D.Area) : Finset D.Area :=
  if h : i ∈ D.adjacentAreas t then (D.tree_cut h).choose_spec.choose else ∅

theorem cutAreas_ok (h : i ∈ D.adjacentAreas t) : ∃ U, D.IsCut i t U (D.cutAreas t i) := by
  rw [cutAreas,dif_pos h]
  exact ⟨_,(D.tree_cut h).choose_spec.choose_spec⟩

theorem beacon_hit {U : Finset D.Gate} {V : Finset D.Area}
    (h : i ∈ D.adjacentAreas t) (c : D.IsCut i t U V) (u : D.Gate) :
    D.beacon u i t=if u ∈ U then 1 else 0 := by
  have r := D.cut_formula h c (D.beacon u)
  simp only [D.beacon_col,D.beacon_row,sum_add_distrib,D.shore_rank h c,
    sum_const,nsmul_eq_mul,mul_one,sum_ite_eq] at r
  omega

theorem compass (h : i ∈ D.adjacentAreas t) (g : u ∈ D.split.neighbors j) :
    D.beacon u i t=(if j ∈ D.cutAreas t i then (1:ℤ) else 0)+
      (if j=i then (if u=t then 1 else 0) else 0) := by
  obtain ⟨U,c⟩ := D.cutAreas_ok h
  simp only [D.beacon_hit h c,c.2.2 j u g]
  by_cases e : j=i
  · subst j
    simp [c.2.1]
  simp [e]

theorem compass_sum (t : D.Gate) (j : D.Area) :
    (∑ i ∈ D.adjacentAreas t, if j ∈ D.cutAreas t i then (1:ℤ) else 0)=
      (D.numRegion t:ℤ)-1 := by
  let u : D.Gate := ⟨D.route j t.val,D.route_top j t.property⟩
  have g : u ∈ D.split.neighbors j := (D.near j u).mp (D.route_site j t.val)
  have v := D.beacon_col u t
  rw [sum_congr rfl (fun i h => D.compass h g),sum_add_distrib,sum_ite_eq] at v
  by_cases e : u=t
  · have x := D.at_area.mpr (show t ∈ D.split.neighbors j from e ▸ g)
    rw [if_pos x] at v
    omega
  simp only [if_neg e,ite_self,add_zero] at v
  exact v

noncomputable def breadth (t : D.Gate) (i : D.Area) : ℕ :=
  ∑ j ∈ D.cutAreas t i, D.massAt j

theorem breadth_sum (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    (∑ i ∈ D.adjacentAreas t, (D.breadth t i:ℤ))=
      (D.A.card:ℤ)*((D.numRegion t:ℤ)-1) := by
  have h (i : D.Area) : (D.breadth t i:ℤ)=
      ∑ j, (D.massAt j:ℤ)*(if j ∈ D.cutAreas t i then 1 else 0) := by
    simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
      univ_inter,breadth,Nat.cast_sum]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← mul_sum,D.compass_sum]
  rw [← sum_mul,← Nat.cast_sum,D.total_massAt hk a]

end World
end Hex.Honey
