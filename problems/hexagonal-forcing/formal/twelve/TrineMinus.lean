import TrineOne
import TrineSites

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem free_profile (hk : 3≤k) (a : Optimal D.A k) (h : D.fee i=0) :
    D.StandardHub i ∨ D.StandardSix i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have := D.fee_cast hk a i
  exact (D.gap_rule hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 i).2.2 (by omega)

theorem hub_three_joints (hk : 3≤k) (a : Optimal D.A k) (h : i ∈ D.hubs)
    (v : (D.joint i).card=3) : D.losses.Nonempty := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  obtain ⟨b,c⟩ := D.atHub.mp h
  have n : D.fee i≠0 := by
    intro y
    rcases D.free_profile hk a y with w|w
    · obtain ⟨t,m⟩ := card_pos.mp (show 0<(D.joint i).card by omega)
      obtain ⟨u,_,g⟩ := D.standard_pair (D.separated (by omega) l) w m
      have := card_insert_le t ({u} : Finset D.Gate)
      rw [card_singleton,← g] at this
      omega
    have := w.1
    omega
  by_contra none
  have w (t) (e : t ∈ D.joint i) : D.debit i t≤1 := by
    have v : 0≤D.valence i t := le_of_not_gt fun b =>
      none ⟨(i,t),D.loss_iff.mpr ⟨D.at_area.mpr (D.at_joint.mp e).1,b⟩⟩
    unfold debit
    omega
  have x := sum_le_sum w
  rw [D.shared_debit hk l z,sum_const,nsmul_eq_mul,mul_one,demand] at x
  have := D.fee_cast hk a i
  omega

theorem loss_branch (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (e : (i,t) ∈ D.losses) :
    3≤(D.joint i).card ∧ D.forkHubs t={i} ∧ D.outerEights r=∅ ∧
    (∀ j, j≠i → j≠r → D.StandardHub j ∨ D.StandardSix j) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  obtain ⟨n,c,d,h,_,_⟩ := D.loss_hub T hk a p e
  obtain ⟨m,b,y⟩ := D.loss_arity hk a e
  have free (j) (j1 : j≠i) (j2 : j≠r) : D.StandardHub j ∨ D.StandardSix j := by
    have := D.fee_pair hk a j2 n j1
    exact D.free_profile hk a (by omega)
  have w := D.atHub.mp h
  refine ⟨?_,?_,?_,free⟩
  · have g (u) (v : u ∈ (D.joint i).erase t) : D.debit i u≤1 := by
      obtain ⟨bad,q⟩ := mem_erase.mp v
      have pos : 0≤D.valence i u := le_of_not_gt fun f =>
        bad (D.minus_unique hk a (D.loss_iff.mpr ⟨D.at_area.mpr (D.at_joint.mp q).1,f⟩) e).2
      unfold debit
      omega
    have j := sum_le_sum g
    rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem y] at j
    have x := D.shared_debit hk l z i
    rw [← add_sum_erase _ _ y,debit,demand] at x
    have := D.fee_cast hk a i
    omega
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨(D.loss_iff.mp e).1,h⟩))
    intro j u
    rw [mem_singleton]
    by_contra v
    obtain ⟨x,q⟩ := mem_inter.mp u
    have away : j≠r := fun e => p.ne' (D.atHub.mp (e ▸ q)).2
    have y : D.StandardHub j := (free j v away).resolve_right (fun d => by
      have := d.1
      have := (D.atHub.mp q).1
      omega)
    have u := (D.standard_slot (D.separated (by omega) l) y
      (D.at_joint.mpr ⟨D.at_area.mp x,by rw [(D.at_fork 3).mp m];decide⟩)).1
    have l' : ({j,i} : Finset D.Area) ⊆ D.adjacentAreas t :=
      insert_subset x (singleton_subset_iff.mpr (D.loss_iff.mp e).1)
    have f := sum_le_sum_of_subset_of_nonneg (f:=fun a => D.debit a t) l'
      (fun _ k _ => (D.debit_range hk l z k).1)
    rw [sum_pair v,D.terminal_debit hk l z,(D.at_fork 3).mp m,debit,debit] at f
    omega
  apply eq_empty_of_forall_notMem
  intro j v
  obtain ⟨u,x⟩ := mem_filter.mp v
  by_cases y : j=i
  · subst j
    omega
  rcases free j y (mem_erase.mp u).1 with q|q
  · have := D.atHub.mp q.1
    omega
  have := q.1
  omega

end Hex.Honey.World
