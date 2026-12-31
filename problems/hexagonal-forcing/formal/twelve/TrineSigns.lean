import TrineMinor

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem port_budget (hk : 3≤k) (a : Optimal D.A k) (m : i ∈ D.adjacentAreas t) :
    D.target i + 1 - D.valence i t ≤ ((D.ports (D.hue t.val) i).card:ℤ) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨_,x,y⟩ := D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
  have d := D.separated (by omega) l
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at z
  have s : (D.figures i).q+4*(D.figures i).D≤12 := by omega
  have b := D.hue_port d m
  have v := sum_le_sum (s:= (D.ports (D.hue t.val) i).erase t.val)
    (fun _ e => D.weight_bound d l x y s (c:=D.hue t.val) (mem_erase.mp e).2)
  rw [sum_const,card_erase_of_mem b,nsmul_eq_mul,mul_one] at v
  have w := card_pos.mpr ⟨_,b⟩
  rw [D.target_eq d x y (D.hue t.val),← add_sum_erase _ _ b,valence]
  omega

theorem two_port_card (hk : 3≤k) (a : Optimal D.A k) (q : (D.figures r).q=2) (c : Bool) :
    (D.ports c r).card=1 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have n (b : Bool) : 0<(D.ports b r).card := by
    obtain ⟨t,h,u⟩ := D.port_each b r
    exact card_pos.mpr ⟨t.val,D.atPort.mpr ⟨(D.near r t).mpr h,u⟩⟩
  have := D.ports_count (D.separated (by omega) l) r c
  have := n c
  have := n (!c)
  omega

theorem root_nonnegative (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (m : r ∈ D.adjacentAreas t) : 0≤D.valence r t := by
  by_contra! b
  have y := D.loss_iff.mpr ⟨m,b⟩
  obtain ⟨x,v,w⟩ := D.loss_arity hk a y
  have u := D.debit_subset hk a (singleton_subset_iff.mpr w)
  rw [sum_singleton,debit,demand] at u
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  have c := D.root_cost hk a p
  have f := D.fee_cast hk a r
  have g := D.port_budget hk a m
  have h : (D.figures r).q=2 ∨ (D.figures r).q=5 := by omega
  unfold gap at f
  rcases h with h|h
  · rw [D.two_port_card hk a h] at g
    omega
  have := D.minor_fifth T hk a p h x
  omega

theorem loss_hub (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (b : (i,t) ∈ D.losses) :
    i≠r ∧ D.fee r=2 ∧ D.fee i=1 ∧ i ∈ D.hubs ∧
      ((D.figures r).q=2 ∨ (D.figures r).q=5) ∧ (D.forks 3).card=1 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨m,v⟩ := D.loss_iff.mp b
  have no : i≠r := by
    rintro rfl
    exact v.not_ge (D.root_nonnegative T hk a p m)
  obtain ⟨_,d,f⟩ := (D.loss_fee hk a p b).2.resolve_left (fun e => no e.1)
  obtain ⟨x,h,w⟩ := D.loss_arity hk a b
  have c := D.fee_cast hk a r
  have g := D.demand_pos hk a r
  rw [demand] at g
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  have y := D.fork_bound T hk a p
  have := card_pos.mpr (show (D.forks 3).Nonempty from ⟨t,x⟩)
  refine ⟨no,d,f,?_,by omega,by omega⟩
  have j := D.next_flat hk a (D.large_fee hk a (by omega : 2≤D.gap r) no)
  have u := D.debit_subset hk a (singleton_subset_iff.mpr w)
  rw [sum_singleton,debit,demand] at u
  have r' := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at r'
  have e := D.fee_cast hk a i
  have q : (D.figures i).q=4 ∨ (D.figures i).q=6 := by omega
  rcases q with q|q
  · exact D.atHub.mpr ⟨q,j⟩
  have b' := D.port_budget hk a m
  rw [D.six_split (D.separated (by omega) l) (D.optimal_compact hk a i) q j] at b'
  unfold gap at e
  omega

end Hex.Honey.World
