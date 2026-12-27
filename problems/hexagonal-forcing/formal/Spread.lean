import Deficit

/-! Propagation on the pruned incidence tree. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

theorem linked (P : D.Gate → Prop)
    (s : ∀ i, ∀ t ∈ D.joint i, ∀ u ∈ D.joint i, P t → P u)
    {u : D.Gate} (a : t ∈ D.joint i) (b : u ∈ D.joint j) (p : P t) :
    P u := by
  let A := fun i => ∃ t ∈ D.joint i, P t
  let Q := fun v => ∃ j ∈ D.adjacentAreas v, A j
  let Z : D.Area ⊕ D.Gate → Prop := Sum.elim A Q
  have step (e) (m : e ∈ D.split.incidences) :
      Z ((Partition.bip D.Area D.Gate).left e) ↔ Z ((Partition.bip D.Area D.Gate).right e) := by
    have h := (D.split.at_i ..).mpr ((D.split.inc _).mp m)
    have w := D.at_area.mpr h
    change A e.1 ↔ Q e.2
    refine ⟨fun x => ⟨_,w,x⟩,?_⟩
    rintro ⟨r,k,z⟩
    by_cases g : e.1=r
    · exact g.symm ▸ z
    have d : 2 ≤ D.numRegion e.2 := by
      rw [← D.area_card]
      exact one_lt_card.mpr ⟨e.1,w,r,k,g⟩
    obtain ⟨v,n,y⟩ := z
    exact ⟨e.2,D.at_joint.mpr ⟨h,d⟩,s _ _ n _ (D.at_joint.mpr ⟨D.at_area.mp k,d⟩) y⟩
  have x : A i := ⟨_,a,p⟩
  have y : A j := D.split.connected.conn Z step (.inl i) (mem_univ _) x (.inl j) (mem_univ _)
  obtain ⟨v,h,w⟩ := y
  exact s _ _ h _ b w

theorem joint_shared (a : t ∈ D.joint i) : ¬ D.Alone i t.val := by
  obtain ⟨_,e⟩ := D.at_joint.mp a
  rw [← D.area_card] at e
  obtain ⟨j,h,n⟩ := exists_mem_ne e i
  exact fun p => n (p j ((D.near ..).mpr (D.at_area.mp h)))

theorem shared_switch (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (h : i ∈ D.hubs) (a : t ∈ D.joint i) :
    D.debit i t=1 ∨ D.debit i t=2 := by
  obtain ⟨_,x,y⟩ := D.side_totals hk l z
  have s := D.separated (by omega) l
  have u := D.at_area.mpr (D.at_joint.mp a).1
  have v : D.valence i t ≤ 0 :=
    D.hub_weight s l x y (D.hue_port s u) (D.joint_shared a) h
  have := (D.edge_weight hk l z u).2.1
  unfold debit
  omega

theorem leaf_cost (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (h : (D.joint i).card=1)
    (even : (D.figures i).q%2=0) (a : t ∈ D.joint i) :
    D.debit i t=D.demand i ∧ (D.demand i=0 ∨ D.demand i=2) := by
  have e : D.joint i={t} := eq_singleton_iff_unique_mem.mpr
    ⟨a, fun _ b => card_le_one.mp h.le _ b _ a⟩
  have y := D.shared_debit hk l z i
  rw [e,sum_singleton] at y
  have m := D.at_area.mpr (D.at_joint.mp a).1
  have := D.debit_range hk l z m
  have := (D.arity hk l z t).1
  unfold demand at *
  omega

theorem switch_cost (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (h : (D.joint i).card=2)
    (hub : i ∈ D.hubs) (a : t ∈ D.joint i) :
    D.demand i=2*D.debit i t := by
  obtain ⟨u,b,n⟩ := exists_mem_ne (show 1 < (D.joint i).card by omega) t
  have e : D.joint i={u,t} := by
    apply Eq.symm
    exact eq_of_subset_of_card_le (insert_subset b (singleton_subset_iff.mpr a)) (by simp [h,n])
  have := D.shared_switch hk l z hub a
  have := D.shared_switch hk l z hub b
  have := (D.atHub.mp hub).1
  have y := D.shared_debit hk l z i
  rw [e,sum_pair n] at y
  unfold demand at *
  omega

theorem total_demand (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) : (∑ i,D.demand i)+1=(Fintype.card D.Area:ℤ) := by
  have h := D.balance_sum univ D.debit
  simp only [D.terminal_debit hk l z,inter_univ,D.area_debit hk l z,sum_sub_distrib,
    ← Nat.cast_sum,sum_const,nsmul_eq_mul,mul_one,card_univ] at h
  have := D.num_sum
  omega

end Hex.Honey.World
