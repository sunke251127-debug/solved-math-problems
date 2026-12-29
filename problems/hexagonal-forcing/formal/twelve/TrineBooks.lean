import TrineSigns

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem paid_away (hk : 3≤k) (a : Optimal D.A k) (n : i≠r) :
    D.fee i + D.fee r ≤ (k-3)%4 := by
  have x := single_le_sum (f:=D.fee) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨n,mem_univ i⟩)
  have := D.fee_rest hk a r
  omega

theorem trine_populations (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D) :
    Fintype.card D.Area=2*((k-3)/4)+1+(D.figures r).D := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  rw [D.count_areas hk l (D.clean_min a.2.2.1 a.2.2.2).2.1, sum_eq_single_of_mem r (mem_univ r)]
  intro i _ n
  exact Nat.eq_zero_of_not_pos (fun b => n (D.positive_unique hk a p b))

noncomputable def outerEights (r : D.Area) :=
  (univ.erase r).filter (fun i => (D.figures i).q=8)

theorem flat_away (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (n : i≠r) :
    (D.figures i).D=0 ∧ ((D.figures i).q=4 ∨ (D.figures i).q=6 ∨
      ((D.figures i).q=8 ∧ D.fee i=1)) := by
  have h := D.root_cost hk a p
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at z
  have := D.paid_away hk a n
  have := D.fee_cast hk a i
  have g := D.demand_pos hk a i
  rw [demand] at g
  have f : (D.figures i).D=0 :=
    Nat.eq_zero_of_not_pos (fun b => n (D.positive_unique hk a p b))
  exact ⟨f,by omega⟩

theorem trine_census (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D) :
    (D.outerEights r).card + D.fee r ≤ (k-3)%4 ∧
    2*D.hubs.card+2*((k-3)%4)+6 =
      2*((k-3)/4)+5*(D.figures r).D+(D.figures r).q+2*(D.outerEights r).card := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have c := D.trine_populations hk a p
  have z := (D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  have d : (univ.erase r ∩ D.hubs)=D.hubs := by
    have s : D.hubs ⊆ univ.erase r := fun i n => mem_erase.mpr
      ⟨fun e => p.ne' (D.atHub.mp (e ▸ n)).2,mem_univ _⟩
    exact inter_eq_right.mpr s
  have count (i) (b : i ∈ univ.erase r) :
      (D.figures i).q + (if i ∈ D.hubs then 2 else 0)=
        6+(if (D.figures i).q=8 then 2 else 0) := by
    obtain ⟨v,u⟩ := D.flat_away hk a p (mem_erase.mp b).1
    simp only [D.atHub,v,and_true]
    split_ifs <;> omega
  have e := sum_congr (s₁:=univ.erase r) rfl count
  have f : ((univ.erase r).filter fun i => (D.figures i).q=8)=D.outerEights r := rfl
  have y := D.total_ends
  rw [← add_sum_erase _ _ (mem_univ r)] at y
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,d,f,sum_const,
    smul_eq_mul,card_erase_of_mem (mem_univ r),card_univ] at e
  have fee (i) (b : i ∈ univ.erase r) : (if (D.figures i).q=8 then 1 else 0)≤D.fee i := by
    have := D.flat_away hk a p (mem_erase.mp b).1
    split <;> omega
  have m := sum_le_sum fee
  simp only [← sum_filter,f,sum_const,smul_eq_mul,mul_one] at m
  have := D.fee_rest hk a r
  omega

theorem trine_plain (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (full : D.fee r=(k-3)%4) (n : i≠r) : D.StandardHub i ∨ D.StandardSix i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have := D.paid_away hk a n
  have := D.fee_cast hk a i
  have := D.root_cost hk a p
  exact (D.gap_rule hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 i).2.2 (by omega)

end Hex.Honey.World
