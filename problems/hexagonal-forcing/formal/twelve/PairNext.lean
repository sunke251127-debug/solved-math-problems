import PairRanks
import MirrorBudget

/-! The central region has at least four different neighbours whenever the incidence tree is nontrivial. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace PairAxes
variable {D} (p : D.PairAxes)

theorem near_many (hk : 7≤k) (a : Optimal D.A k) (b : p.half.areaMap i=i)
    (c : p.first.areaMap i=i) : 4≤(univ.filter (D.NextArea i)).card := by
  let X := univ.filter (D.NextArea i)
  have h : 0<X.card := by
    have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
    have y := D.count_areas (by omega : 3≤k) l (D.clean_min a.2.2.1 a.2.2.2).2.1
    obtain ⟨t,u⟩ := D.joint_exists (by omega) i
    obtain ⟨j,n,v⟩ := D.pair_regions u
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,n,t,(D.at_joint.mp u).1,
      (D.at_joint.mp v).1⟩⟩
  have move (q : D.Wheel) (e : q.areaMap i=i) : ∀ j ∈ X, q.areaMap j ∈ X := by
    intro j m
    obtain ⟨n,t,x,y⟩ := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_univ _,fun f => n (q.area_action.injective (f.trans e.symm)),
      q.gateMap t,e ▸ q.port x,q.port y⟩
  have w : i ∉ X := fun u => (mem_filter.mp u).2.1 rfl
  exact Nat.le_of_dvd h (p.count_four (by omega) a b c X w (move _ b) (move _ c))

theorem near_small (hk : 7≤k) (a : Optimal D.A k) (b : p.half.areaMap i=i)
    (c : p.first.areaMap i=i) (u : D.Binary) : 4≤(D.figures i).q := by
  let X := univ.filter (D.NextArea i)
  let Y (t : D.Gate) := (D.adjacentAreas t).erase i
  have m : X ⊆ (D.split.neighbors i).biUnion Y := by
    intro j v
    obtain ⟨n,t,w,e⟩ := (mem_filter.mp v).2
    exact mem_biUnion.mpr ⟨t,w,mem_erase.mpr ⟨n,D.at_area.mpr e⟩⟩
  have h : ∀ t ∈ D.split.neighbors i, (Y t).card≤1 := by
    intro t v
    rw [show Y t=(D.adjacentAreas t).erase i by rfl,card_erase_of_mem (D.at_area.mpr v)]
    have := u t
    omega
  calc
    4 ≤ X.card := p.near_many hk a b c
    _ ≤ _ := card_le_card m
    _ ≤ ∑ t ∈ D.split.neighbors i, (Y t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ D.split.neighbors i, (1:ℕ) := sum_le_sum h
    _ = (D.figures i).q := by rw [sum_const,smul_eq_mul,mul_one]; rfl

theorem light_neighbour (hk : 7≤k) (a : Optimal D.A k) (b : p.half.areaMap i=i)
    (c : p.first.areaMap i=i) :
    ∃ j, D.NextArea i j ∧ (D.StandardHub j ∨ D.StandardSix j) := by
  have m : 3≤k := by omega
  let X := univ.filter (D.NextArea i)
  have f : 4≤X.card := p.near_many hk a b c
  obtain ⟨j,u,v⟩ : ∃ j ∈ X, D.fee j=0 := by
    by_contra! z
    have w : (∑ _j ∈ X, (1:ℕ)) ≤ ∑ j, D.fee j := by
      calc
        _ ≤ ∑ j ∈ X, D.fee j := sum_le_sum (fun j l => Nat.pos_of_ne_zero (z j l))
        _ ≤ _ := sum_le_sum_of_subset (subset_univ X)
    rw [D.sum_fee m a,sum_const,smul_eq_mul,mul_one] at w
    omega
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have e := D.fee_cast m a j
  rw [v] at e
  exact ⟨j,(mem_filter.mp u).2,(D.gap_rule m l
    (D.clean_min a.2.2.1 a.2.2.2).2.1 j).2.2 (by omega)⟩

end PairAxes

end Hex.Honey.World
