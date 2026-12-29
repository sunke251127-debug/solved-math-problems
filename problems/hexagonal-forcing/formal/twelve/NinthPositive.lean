import NinthFlat

/-! In the two positive-defect branches there is just one non-hub
with two joints. The two-port area cannot be that middle region. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

structure NineMiddle (r j : D.Area) : Prop where
  best : Optimal D.A 9
  binary : D.Binary
  pos : 0<(D.figures r).D
  fee : D.fee r=2
  cases : ((D.figures r).q=2 ∧ (D.figures r).D=2 ∧
      Fintype.card D.Area=5 ∧ D.hubs.card=2 ∧ j≠r) ∨
    ((D.figures r).q=5 ∧ (D.figures r).D=1 ∧
      Fintype.card D.Area=4 ∧ D.hubs.card=1)
  ordinary : ∀ i, i≠r → D.StandardHub i ∨ D.StandardSix i
  central : j ∉ D.hubs
  degree : (D.joint j).card=2
  leaf : ∀ i, i≠j → i ∉ D.hubs → (D.joint i).card=1

theorem locate_middle (hk : 3≤k) (a : Optimal D.A k) (z : D.forks 3=∅)
    (c : Fintype.card D.Area=D.hubs.card+3) :
    ∃ j, 1+(if j ∈ D.hubs then 1 else 0)<(D.joint j).card := by
  by_contra! n
  have h := D.total_surplus hk a (by omega)
  have w (i) : D.surplusAt i=0 := by
    have := D.local_surplus hk a (by omega) i
    have := n i
    omega
  rw [sum_eq_zero (fun i _ => w i),z,card_empty] at h
  omega

theorem ninth_positive (a : Optimal D.A 9) (x : D.forks 3=∅) (p : 0<(D.figures r).D) :
    ∃ j, D.NineMiddle r j := by
  have hk : 3≤9 := by decide
  have l : Lower (OrderStates D.le) 9 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have g := D.fee_cast hk a r
  have cost := D.root_cost hk a p
  have f : D.fee r=2 := by omega
  have o := D.trine_census hk a p
  have y := D.trine_populations hk a p
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  have w := D.demand_pos hk a r
  rw [demand] at w
  have c : Fintype.card D.Area=D.hubs.card+3 := by omega
  have u : ∀ i, i≠r → D.StandardHub i ∨ D.StandardSix i :=
    fun _ n => D.trine_plain hk a p f n
  obtain ⟨j,h⟩ := D.locate_middle hk a x c
  have b : j ∉ D.hubs := by
    intro m
    have n : j≠r := fun e => p.ne' (D.atHub.mp (e ▸ m)).2
    have d := (u j n).resolve_right (fun v => by
      have := v.1
      have := (D.atHub.mp m).1
      omega)
    rw [if_pos m] at h
    obtain ⟨t,i⟩ := card_pos.mp (show 0<(D.joint j).card by omega)
    obtain ⟨v,_,e⟩ := D.standard_pair (D.separated (by decide) l) d i
    have := card_insert_le t ({v} : Finset D.Gate)
    rw [card_singleton] at this
    rw [e] at h
    omega
  obtain ⟨v,m⟩ := D.surplus_one hk a (by omega) (by rw [x,card_empty];omega) h
  rw [if_neg b] at v
  refine ⟨j,a,D.binary_of_no_triples hk a x,p,f,?_,u,b,v,fun i n t => ?_⟩
  · have t : (D.figures r).q=2 → j≠r := by
      intro q e
      subst j
      have t : D.joint r ⊆ D.split.neighbors r := filter_subset ..
      have a' : (D.split.neighbors r).card=2 := q
      have m := D.all_shared_target hk a (D.two_sites hk a q)
        (eq_of_subset_of_card_le t (by omega)).symm.subset
      rw [gap] at g
      omega
    by_cases e : (D.figures r).q=2
    · exact .inl ⟨e,by omega,by omega,by omega,t e⟩
    exact .inr ⟨by omega,by omega,by omega,by omega⟩
  simpa [t] using m i n

end Hex.Honey.World
