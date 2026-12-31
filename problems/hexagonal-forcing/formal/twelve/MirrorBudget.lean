import MirrorFixed
import PairParity
import SmallTrees

/-! The twelve-terminal center fixes the number of hubs. Every hub then has a different reflected partner. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {D}

theorem Mirror.large_center (p : D.Mirror) (hk : 3≤k) (a : Optimal D.A k)
    (b : p.areaMap i=i) (z : (D.figures i).q=12)
    (d : ∀ j, (D.figures j).D=0) (m : 3 ∣ (k-3)/4) : k%24=6 := by
  have f : 2 ∣ D.qty 0 := by
    rw [D.qty_card]
    apply paired_card p.area_action
    · intro j m
      have h := (mem_filter.mp m).2
      exact mem_filter.mpr ⟨mem_univ _,by
        have e : (D.figures (p.areaMap j)).D=(D.figures j).D := (d _).trans (d _).symm
        rw [tag,p.port_size,e]
        exact h⟩
    intro j m r
    have u := p.unique_area hk a b r
    have h := (mem_filter.mp m).2
    rw [u,tag,z] at h
    simp at h
  have w : 0<D.qty 12 := by
    rw [D.qty_card]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [tag,z]⟩⟩
  have y := D.optimal_options hk a.2.2.1 a.2.2.2
  unfold candidate at y
  have r : (k-3)%4=0 ∨ (k-3)%4=1 ∨ (k-3)%4=2 ∨ (k-3)%4=3 := by omega
  rcases r with h|h|h|h <;> rw [h,Options] at y <;> omega

def NextArea (D : World) (i j : D.Area) : Prop :=
  j≠i ∧ ∃ t, t ∈ D.split.neighbors i ∧ t ∈ D.split.neighbors j

theorem ThirdTurn.next (p : D.ThirdTurn) (b : p.areaMap i=i)
    (z : D.NextArea i j) : D.NextArea i (p.areaMap j) := by
  obtain ⟨n,t,m,w⟩ := z
  exact ⟨fun e => n (p.area_action.inj (e.trans b.symm)),p.gateMap t,
    b ▸ p.port m,p.port w⟩

theorem Mirror.next (p : D.Mirror) (b : p.areaMap i=i)
    (z : D.NextArea i j) : D.NextArea i (p.areaMap j) := by
  obtain ⟨n,t,m,w⟩ := z
  exact ⟨fun e => n (p.area_action.injective (e.trans b.symm)),p.gateMap t,
    b ▸ p.port m,p.port w⟩

theorem ThirdTurn.some_light (p : D.ThirdTurn) (q : D.Mirror)
    (hk : 7≤k) (a : Optimal D.A k) (b : p.areaMap i=i) (r : q.areaMap i=i) :
    ∃ j, D.NextArea i j ∧ (D.StandardHub j ∨ D.StandardSix j) := by
  have m : 3≤k := by omega
  let X := univ.filter (D.NextArea i)
  have h : 0<X.card := by
    have c := D.area_count_flat m a (p.no_defect m a)
    obtain ⟨t,u⟩ := D.joint_exists (by omega) i
    obtain ⟨j,n,v⟩ := D.pair_regions u
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,n,t,(D.at_joint.mp u).1,
      (D.at_joint.mp v).1⟩⟩
  have d : 3 ∣ X.card := by
    refine p.area_action.card_three (fun j u =>
      mem_filter.mpr ⟨mem_univ _,p.next b (mem_filter.mp u).2⟩) ?_
    exact fun j u e => (mem_filter.mp u).2.1 (p.unique_center m a e b)
  have f : 2 ∣ X.card := by
    refine paired_card q.area_action (fun j u =>
      mem_filter.mpr ⟨mem_univ _,q.next r (mem_filter.mp u).2⟩) ?_
    exact fun j u e => (mem_filter.mp u).2.1 (q.unique_area m a r e)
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

end Hex.Honey.World
