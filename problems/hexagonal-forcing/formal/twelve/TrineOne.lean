import TrineTypes

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem light_root (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (b : D.fee r=2) (m : t ∈ D.forks 3) :
    D.valence r t=1 ∧
    (((D.figures r).q=2 ∧ (D.figures r).D=2) ∨ ((D.figures r).q=5 ∧ (D.figures r).D=1)) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  have d := D.demand_pos hk a r
  rw [demand] at d
  have g := D.fee_cast hk a r
  have v : ((D.figures r).q=2 ∧ (D.figures r).D=2) ∨
      ((D.figures r).q=5 ∧ (D.figures r).D=1) := by omega
  refine ⟨?_,v⟩
  have n := D.at_area.mpr (D.at_joint.mp (D.root_near hk a p m)).1
  unfold gap at g
  rcases v with q|q
  · rw [D.pair_value hk a q.1 n]
    omega
  have := D.port_budget hk a n
  have := D.minor_fifth T hk a p q.1 m
  have := D.valence_le hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 n
  omega

theorem residue_one_profile (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (e : k%4=1) (m : t ∈ D.forks 3) :
    9≤k ∧ D.forks 3={t} ∧ D.losses=∅ ∧ D.fee r=2 ∧
    D.valence r t=1 ∧ (D.forkHubs t).card=2 ∧
    (∀ i, i≠r → D.StandardHub i ∨ D.StandardSix i) ∧
    (((D.figures r).q=2 ∧ (D.figures r).D=2 ∧ D.hubs.card=(k-3)/4+1) ∨
     (13≤k ∧ (D.figures r).q=5 ∧ (D.figures r).D=1 ∧ D.hubs.card=(k-3)/4)) := by
  have := D.root_cost hk a p
  have b : D.fee r=2 := by omega
  obtain ⟨w,v⟩ := D.light_root T hk a p b m
  have c := (D.limited_triples T hk a).2.2 e
  have h := D.hub_tally hk a p (by omega) m
  have d := (D.fork_min hk a ⟨_,m⟩).1
  have l : D.losses=∅ := by
    by_contra y
    have := D.loss_min hk a (nonempty_iff_ne_empty.mpr y)
    omega
  refine ⟨d,(eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
    (by rw [card_singleton];exact c)).symm,l,b,w,by omega,
    fun _ n => D.trine_plain hk a p (by omega) n,?_⟩
  have x := D.trine_census hk a p
  have y : (D.forkHubs t).card ≤ D.hubs.card := card_le_card inter_subset_right
  rcases v with j|j
  · exact .inl ⟨j.1,j.2,by omega⟩
  exact .inr ⟨by omega,j.1,j.2,by omega⟩

theorem ninth_shape (T : TrineTables) (a : Optimal D.A 9) (m : t ∈ D.forks 3) :
    ∃ r, D.forks 3={t} ∧ (D.figures r).q=2 ∧ (D.figures r).D=2 ∧
      Fintype.card D.Area=5 ∧ D.hubs.card=2 ∧ D.forkHubs t=D.hubs ∧
      ∀ i, i≠r → D.StandardHub i ∨ D.StandardSix i := by
  obtain ⟨r,p,_⟩ := D.ternary_root (by decide) a m
  obtain ⟨_,s,_,_,_,d,u,h⟩ := D.residue_one_profile T (by decide) a p (by decide) m
  obtain ⟨q,b,c⟩ := h.resolve_right (fun w => by have := w.1;omega)
  have y := D.trine_populations (by decide) a p
  exact ⟨r,s,q,b,by omega,c,eq_of_subset_of_card_le inter_subset_right (by omega),u⟩

end Hex.Honey.World
