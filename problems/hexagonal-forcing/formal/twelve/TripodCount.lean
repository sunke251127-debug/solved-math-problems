import NegativeOnce
import BalancedLeaf
import SixProfiles

/-! A root incident to all ternary gates incurs its own degree cost.
This sharpens the aggregate degree inequality even with no holes in the outer layer. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem fork_budget (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D) :
    D.hubs.card+1+2*(D.forks 3).card ≤ Fintype.card D.Area := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  letI := D.area_non (by omega) l
  obtain ⟨h,x,y⟩ := D.side_totals hk l z
  obtain ⟨b,d,_⟩ := D.fork_count hk l z
  have rt : r ∉ D.hubs := fun e => p.ne' (D.atHub.mp e).2
  let f (i : D.Area) := 1+(if i ∈ D.hubs then 1 else 0)
  have min (i : D.Area) (_ : i ∈ univ.erase r) : f i≤(D.joint i).card := by
    have c : 1 < Fintype.card D.Area := by
      have u := D.count_areas hk l z
      have ax : (D.figures r).D ≤ ∑ j, (D.figures j).D := single_le_sum (f:=fun j => (D.figures j).D)
        (fun _ _ => Nat.zero_le _) (mem_univ r)
      omega
    unfold f
    split
    next m => exact D.hub_degree (D.separated (by omega) l) l (by omega) x y m
    next => exact card_pos.mpr (D.joint_exists c i)
  have e : (∑ i, f i)=Fintype.card D.Area+D.hubs.card := by
    unfold f
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  rw [← add_sum_erase _ f (mem_univ r),show f r=1 by simp [f,rt]] at e
  rw [← add_sum_erase _ _ (mem_univ r)] at d
  have q := card_le_card (D.root_near hk a p)
  have := sum_le_sum min
  omega

theorem area_budget (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D) :
    Fintype.card D.Area ≤ D.hubs.card+(k-3)/4+(k-3)%4 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have h := D.count_areas hk l z
  have q := D.total_ends
  have f := (D.side_totals hk l z).1
  have g (i : D.Area) (_ : i ∈ univ) : 6 ≤
      (D.figures i).q + 2*(D.figures i).D + (if i ∈ D.hubs then 2 else 0) := by
    have b := D.region_list hk a.2.2.1 a.2.2.2 i
    unfold Region.listed at b
    split
    · omega
    next n =>
      have g := mt D.atHub.mpr n
      omega
  have e := sum_le_sum g
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,smul_eq_mul] at e
  have ax : (D.figures r).D ≤ ∑ j, (D.figures j).D := single_le_sum (f:=fun j => (D.figures j).D)
    (fun _ _ => Nat.zero_le _) (mem_univ r)
  omega

theorem fork_limit (hk : 3≤k) (a : Optimal D.A k) (v : (D.forks 3).Nonempty) :
    2≤(k-3)%4 ∧ 2*(D.forks 3).card+1 ≤ (k-3)/4+(k-3)%4 := by
  obtain ⟨t,m⟩ := v
  obtain ⟨r,p,_⟩ := D.ternary_root hk a m
  have := D.fork_budget hk a p
  have := D.area_budget hk a p
  have := D.root_cost hk a p
  omega

theorem two_forks_min (hk : 3≤k) (a : Optimal D.A k) (e : 2≤(D.forks 3).card) :
    14≤k ∧ ((k-3)%4=2 → 17≤k) := by
  have h := D.fork_limit hk a (card_pos.mp (by omega))
  omega

theorem six_no_triples (a : Optimal D.A 6) : D.forks 3=∅ := by
  by_contra n
  obtain ⟨t,o⟩ := nonempty_iff_ne_empty.mpr n
  have hk : 3≤6 := by decide
  obtain ⟨r,h,_⟩ := D.ternary_root hk a o
  have p := D.fork_budget hk a h
  have gt := card_pos.mpr (show (D.forks 3).Nonempty from ⟨t,o⟩)
  have v (i) (w : i ∈ D.hubs) : 3<Fintype.card D.Area := by
    have := card_pos.mpr (show D.hubs.Nonempty from ⟨i,w⟩)
    omega
  rcases D.six_profiles a with d|d|d|d|d|d
  · omega
  · have := d.1;omega
  · have := d.1;omega
  · obtain ⟨c,i,_,_,m,_⟩ := d
    have := v _ m
    omega
  · obtain ⟨c,i,_,_,m,_⟩ := d
    have := v _ m
    omega
  obtain ⟨c,b,y,w,d,f,s,e⟩ := d
  have l : b ≠ y := by rintro rfl;omega
  have m : b ≠ w := by rintro rfl;omega
  have all : ({b,y,w} : Finset D.Area)=univ := eq_univ_of_card _ (by simp [l,m,e,c])
  have g (i : D.Area) : (D.figures i).q=2 ∨ (D.figures i).q=6 := by
    have z : i ∈ ({b,y,w} : Finset D.Area) := by rw [all];simp
    simp only [mem_insert,mem_singleton] at z
    rcases z with rfl|rfl|rfl <;> omega
  obtain ⟨j,t,u,b₁,b₂,ne⟩ := D.short_middle hk a c g
  obtain ⟨_,_,x,_⟩ := D.join_two hk a c (mem_filter.mp b₁).1 (mem_filter.mp b₂).1 ne
  have st := card_pos.mpr (show (D.forks 2).Nonempty from ⟨t,(D.at_fork 2).mpr x.count⟩)
  have := (D.fork_count hk (a.2.2.1 ▸ D.firm (witness_iff D.A))
    (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  omega

theorem fork_min (hk : 3≤k) (a : Optimal D.A k) (v : (D.forks 3).Nonempty) :
    9≤k ∧ (k%4=1 ∨ k%4=2) := by
  have e := D.fork_limit hk a v
  have z := card_pos.mpr v
  have b : k ≠ 6 := by
    rintro rfl
    exact v.ne_empty (D.six_no_triples a)
  omega

theorem loss_min (hk : 3≤k) (a : Optimal D.A k) (v : D.losses.Nonempty) :
    10≤k ∧ k%4=2 := by
  have e := (D.negative_once hk a).2 v
  obtain ⟨⟨i,t⟩,m⟩ := v
  have b := D.fork_min hk a ⟨t,(D.loss_arity hk a m).1⟩
  omega

end Hex.Honey.World
