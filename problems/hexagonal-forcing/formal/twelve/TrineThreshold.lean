import TrineMinus

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem light_fifth_min (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (q : (D.figures r).q=5) (e : k%4=2) (m : t ∈ D.forks 3) :
    14≤k := by
  have f := D.fork_min hk a ⟨_,m⟩
  by_contra! small
  have ten : k=10 := by omega
  subst k
  have c := D.trine_census hk a p
  have cost := D.root_cost hk a p
  have l : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have list := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at list
  have one : (D.figures r).D=1 := by omega
  have n : D.hubs.card=(D.outerEights r).card := by omega
  have g := D.at_area.mpr (D.at_joint.mp (D.root_near hk a p m)).1
  have two : D.fee r=2 := by
    by_contra b
    have v := D.hub_tally hk a p (by omega) m
    have w := D.root_nonnegative T hk a p g
    have h : (D.forkHubs t).card≤D.hubs.card := card_le_card inter_subset_right
    omega
  have w := (D.light_root T hk a p two m).1
  have clear : D.losses=∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨i,u⟩ v
    have y := (D.loss_hub T hk a p v).2.2.2.1
    have h := (D.loss_branch T hk a p v).2.2.1
    have := card_pos.mpr (show D.hubs.Nonempty from ⟨_,y⟩)
    rw [h,card_empty] at n
    omega
  have three := (D.at_fork 3).mp m
  have deg : ((D.adjacentAreas t).erase r).card=2 := by
    rw [card_erase_of_mem g,D.area_card,three]
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp deg
  have x := mem_erase.mp (eq.symm ▸ mem_insert_self i ({j} : Finset D.Area) :
      i ∈ (D.adjacentAreas t).erase r)
  have y := mem_erase.mp (eq.symm ▸ mem_insert_of_mem (mem_singleton_self j) :
      j ∈ (D.adjacentAreas t).erase r)
  have sum := D.terminal_debit hk l z t
  rw [← add_sum_erase _ _ g,eq,sum_pair ne,three,debit,w] at sum
  have bound (i : D.Area) (v : i ∈ D.adjacentAreas t) : D.debit i t ≤ 1 := by
    have h : 0≤D.valence i t := le_of_not_gt fun s => by
      have b := D.loss_iff.mpr ⟨v,s⟩
      rw [clear] at b
      exact notMem_empty _ b
    unfold debit
    omega
  have := bound i x.2
  have := bound j y.2
  have positive (b : D.Area) (away : b≠r) (v : b ∈ D.adjacentAreas t)
      (val : 1≤D.debit b t) (no : b ∉ D.hubs) :
      D.fee b=1 ∧ D.outerEights r=∅ := by
    have flat := D.flat_away hk a p away
    have pay := D.paid_away hk a away
    have u := D.debit_subset hk a (singleton_subset_iff.mpr
      (D.at_joint.mpr ⟨D.at_area.mp v,by omega⟩))
    rw [sum_singleton,demand] at u
    have := D.fee_cast hk a b
    rw [D.atHub] at no
    have six : (D.figures b).q=6 ∧ D.fee b=1 := by omega
    refine ⟨six.2,eq_empty_of_forall_notMem ?_⟩
    intro d a'
    obtain ⟨n',high⟩ := mem_filter.mp a'
    have ar := (mem_erase.mp n').1
    have nd : b≠d := by rintro rfl;omega
    have := D.fee_pair hk a away ar nd
    have := D.flat_away hk a p ar
    omega
  by_cases left : i ∈ D.hubs
  · have right : j ∉ D.hubs := fun h => by
      have := one_lt_card.mpr ⟨i,left,j,h,ne⟩
      omega
    have := card_pos.mpr (show D.hubs.Nonempty from ⟨_,left⟩)
    rw [(positive j y.1 y.2 (by omega) right).2,card_empty] at n
    omega
  obtain ⟨h,b⟩ := positive i x.1 x.2 (by omega) left
  rw [b,card_empty] at n
  have right : j ∉ D.hubs := fun h => by
    have := card_pos.mpr (show D.hubs.Nonempty from ⟨_,h⟩)
    omega
  have := (positive j y.1 y.2 (by omega) right).1
  have := D.fee_pair hk a x.1 y.1 ne
  omega

end Hex.Honey.World
