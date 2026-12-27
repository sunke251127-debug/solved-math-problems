import AreaLinks
import OuterBranches

/-! Peeling for arbitrary region trees. In particular, three or
more regions meeting one terminal need not be treated as pairwise
edges of a tree. The excess incidence count decreases on deletion. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u : D.Gate}
variable {S T : Finset D.Area}
set_option maxHeartbeats 1000000

noncomputable def excess (S : Finset D.Area) :=
  ∑ t : D.Gate, ((S ∩ D.adjacentAreas t).card-1)

theorem excess_all [Nonempty D.Area] : D.excess univ+1=Fintype.card D.Area := by
  have a := D.num_sum
  have b : D.excess univ+Fintype.card D.Gate=∑ t, D.numRegion t := by
    have h (t : D.Gate) (_m : t ∈ (univ : Finset D.Gate)) :
        (univ ∩ D.adjacentAreas t).card-1+1=D.numRegion t := by
      rw [univ_inter,D.area_card]
      exact Nat.sub_add_cancel (D.area_pos t)
    simpa only [excess,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
      using sum_congr rfl h
  omega

theorem tie_degree (S : Finset D.Area) :
    (∑ i ∈ S, (D.ties S i).card) ≤ 2*D.excess S := by
  have c (i) : D.ties S i=univ.filter fun t => t ∈ D.ties S i := by ext; simp
  calc
    (∑ i ∈ S, (D.ties S i).card) =
        ∑ i ∈ S, (univ.filter fun t => t ∈ D.ties S i).card := by
      exact sum_congr rfl fun i _ => congrArg card (c i)
    _ = ∑ t : D.Gate, (S.filter fun i => t ∈ D.ties S i).card := by
      simp_rw [count_sum]
      rw [sum_comm]
    _ ≤ _ := by
      rw [excess,mul_sum]
      refine sum_le_sum (fun t _ => ?_)
      let X := S.filter fun i => t ∈ D.ties S i
      let Y := S ∩ D.adjacentAreas t
      have sub : X ⊆ Y := by
        intro i m
        obtain ⟨v,b⟩ := mem_filter.mp m
        exact mem_inter.mpr ⟨v,D.at_area.mpr (D.at_joint.mp (D.in_ties.mp b).1).1⟩
      change X.card ≤ 2*(Y.card-1)
      by_cases b : X.Nonempty
      · obtain ⟨i,m⟩ := b
        obtain ⟨_,j,v,z,h⟩ := D.in_ties.mp (mem_filter.mp m).2
        have g : 1 < Y.card := one_lt_card.mpr
          ⟨j,mem_inter.mpr ⟨v,D.at_area.mpr (D.at_joint.mp h).1⟩,i,sub m,z⟩
        have := card_le_card sub
        omega
      simp [not_nonempty_iff_eq_empty.mp b]

theorem peel_exists (a : D.LinkedOn S) (b : D.excess S < S.card) (p : 1<S.card) :
    ∃ i ∈ S, ∃ t, D.ties S i={t} := by
  by_contra! n
  have f (i) (m : i ∈ S) : 2 ≤ (D.ties S i).card := by
    have h := card_pos.mpr (D.ties_nonempty a p m)
    have z : (D.ties S i).card ≠ 1 := fun v =>
      let ⟨t,s⟩ := card_eq_one.mp v
      n i m t s
    omega
  have l := (sum_le_sum f).trans (D.tie_degree S)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at l
  omega

theorem excess_drop (m : i ∈ S) (h : D.ties S i={t}) : D.excess (S.erase i)<D.excess S := by
  obtain ⟨x,j,n,y,z⟩ := D.in_ties.mp (show t ∈ D.ties S i by simp [h])
  apply sum_lt_sum
  · intro u _
    exact Nat.sub_le_sub_right (card_le_card (inter_subset_inter_right (erase_subset i S))) 1
  refine ⟨t,mem_univ t,?_⟩
  have b := mem_inter.mpr ⟨m,D.at_area.mpr (D.at_joint.mp x).1⟩
  have r : 1 < (S ∩ D.adjacentAreas t).card :=
    one_lt_card.mpr ⟨j,mem_inter.mpr ⟨n,D.at_area.mpr (D.at_joint.mp z).1⟩,i,b,y⟩
  have e : S.erase i ∩ D.adjacentAreas t=(S ∩ D.adjacentAreas t).erase i := by
    ext; simp
  rw [e,card_erase_of_mem b]
  omega

end Hex.Honey.World
