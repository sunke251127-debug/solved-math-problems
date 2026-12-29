import TrineRules

/-! The total surplus over degree one at a non-hub and degree two
at a hub is determined by the numbers of areas and three-way contacts. -/
/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

noncomputable def surplusAt (i : D.Area) :=
  (D.joint i).card - (1+(if i ∈ D.hubs then 1 else 0))

theorem local_surplus (hk : 3≤k) (a : Optimal D.A k) (c : 1<Fintype.card D.Area) (i : D.Area) :
    (D.joint i).card=1+(if i ∈ D.hubs then 1 else 0)+D.surplusAt i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  letI := D.area_non (by omega) l
  obtain ⟨h,x,y⟩ := D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
  unfold surplusAt
  symm
  apply Nat.add_sub_of_le
  split
  next m => exact D.hub_degree (D.separated (by omega) l) l (by omega) x y m
  next => exact card_pos.mpr (D.joint_exists c i)

theorem total_surplus (hk : 3≤k) (a : Optimal D.A k) (c : 1<Fintype.card D.Area) :
    (∑ i, D.surplusAt i) + D.hubs.card + (D.forks 3).card + 2 = Fintype.card D.Area := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨b,d,_⟩ := D.fork_count hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
  have e := sum_congr (s₁:=univ) rfl fun i _ => D.local_surplus hk a c i
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at e
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at e
  omega

theorem full_degree (hk : 3≤k) (a : Optimal D.A k) (c : 1<Fintype.card D.Area)
    (h : Fintype.card D.Area=D.hubs.card+(D.forks 3).card+2) (i : D.Area) :
    (D.joint i).card=1+(if i ∈ D.hubs then 1 else 0) := by
  have := D.total_surplus hk a c
  have := single_le_sum (f:=D.surplusAt) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have := D.local_surplus hk a c i
  omega

theorem surplus_one (hk : 3≤k) (a : Optimal D.A k) (c : 1<Fintype.card D.Area)
    (h : Fintype.card D.Area=D.hubs.card+(D.forks 3).card+3)
    (pos : 1+(if r ∈ D.hubs then 1 else 0)<(D.joint r).card) :
    (D.joint r).card=2+(if r ∈ D.hubs then 1 else 0) ∧
    ∀ i, i≠r → (D.joint i).card=1+(if i ∈ D.hubs then 1 else 0) := by
  have := D.total_surplus hk a c
  have v := D.local_surplus hk a c r
  have e := single_le_sum (f:=D.surplusAt) (fun _ _ => Nat.zero_le _) (mem_univ r)
  refine ⟨by omega,?_⟩
  intro i n
  have x := sum_le_sum_of_subset_of_nonneg (f:=D.surplusAt)
    (subset_univ ({i,r} : Finset D.Area)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair n] at x
  have := D.local_surplus hk a c i
  omega

theorem nine_joint (T : TrineTables) (a : Optimal D.A 9) (m : t ∈ D.forks 3)
    (i : D.Area) : (D.joint i).card=1+(if i ∈ D.hubs then 1 else 0) := by
  obtain ⟨_,x,_,_,c,b,_⟩ := D.ninth_shape T a m
  exact D.full_degree (by decide) a (by omega) (by rw [x,card_singleton];omega) i

theorem ten_negative_tree (T : TrineTables) (a : Optimal D.A 10) (e : (i,t) ∈ D.losses) :
    ∃ r, (D.figures r).q=2 ∧ (D.figures r).D=2 ∧ D.hubs={i} ∧
      D.forks 3={t} ∧ Fintype.card D.Area=5 ∧ (D.joint i).card=3 ∧
      (∀ j, j≠i → (D.joint j).card=1) ∧
      (∀ j, j≠i → j≠r → D.StandardSix j) := by
  have hk : 3≤10 := by decide
  have m := (D.loss_arity hk a e).1
  obtain ⟨r,p,_⟩ := D.ternary_root hk a m
  obtain ⟨_,w,_,g,_,x⟩ := D.loss_hub T hk a p e
  obtain ⟨b,_,n,free⟩ := D.loss_branch T hk a p e
  have hd := (D.light_root T hk a p w m).2.resolve_right
    (fun y => by have := D.light_fifth_min T hk a p y.1 (by decide) m;omega)
  have c := D.trine_populations hk a p
  have v := D.trine_census hk a p
  rw [n,card_empty] at v
  have u : D.hubs={i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr g)
    (by rw [card_singleton];omega)).symm
  have z : D.forks 3={t} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
    (by rw [card_singleton];omega)).symm
  obtain ⟨l,f⟩ := D.surplus_one (r:=i) hk a (by omega) (by omega)
    (by rw [if_pos g];omega)
  rw [if_pos g] at l
  refine ⟨r,hd.1,hd.2,u,z,by omega,l,?_,?_⟩
  · intro j h
    simpa [u,h] using f j h
  intro j h q
  exact (free j h q).resolve_left fun o => h (mem_singleton.mp (u ▸ o.1))

end Hex.Honey.World
