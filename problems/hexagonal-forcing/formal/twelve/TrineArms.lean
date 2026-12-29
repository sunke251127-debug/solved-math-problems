import TrineBooks

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

noncomputable def forkHubs (t : D.Gate) := D.adjacentAreas t ∩ D.hubs

theorem pair_value (hk : 3≤k) (a : Optimal D.A k) (q : (D.figures r).q=2)
    (w : r ∈ D.adjacentAreas t) : D.valence r t=D.target r := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have d := D.separated (by omega) l
  obtain ⟨_,x,y⟩ := D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
  have e : D.ports (D.hue t.val) r={t.val} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (D.hue_port d w))
      (by rw [card_singleton,D.two_port_card hk a q])).symm
  rw [D.target_eq d x y (D.hue t.val),e,sum_singleton]
  rfl

theorem full_arm (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (d : D.fee r=(k-3)%4)
    (n : i≠r) (m : i ∈ D.adjacentAreas t) (g : 2≤D.numRegion t) :
    D.debit i t=(if i ∈ D.hubs then 1 else 0) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have u := D.separated (by omega) l
  rcases D.trine_plain hk a p d n with h|h
  · have v := (D.standard_slot u h (D.at_joint.mpr ⟨D.at_area.mp m,g⟩)).1
    rw [debit,v,if_pos h.1]
    decide
  have x : i ∉ D.hubs := fun v => by have := (D.atHub.mp v).1;have := h.1;omega
  have b : D.valence i t=1 := (h.2.2 _).2 _ (D.hue_port u m)
  rw [debit,b,if_neg x]
  decide

theorem hub_tally (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (d : D.fee r=(k-3)%4)
    (m : t ∈ D.forks 3) : ((D.forkHubs t).card:ℤ) = D.valence r t+1 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have b := D.at_area.mpr (D.at_joint.mp (D.root_near hk a p m)).1
  have y := D.terminal_debit hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 t
  have v := (D.at_fork 3).mp m
  rw [v,← add_sum_erase _ _ b,debit] at y
  have e := sum_congr (s₁:=(D.adjacentAreas t).erase r) rfl fun i h =>
    D.full_arm hk a p d (mem_erase.mp h).1 (mem_erase.mp h).2 (by omega)
  have h : (D.adjacentAreas t).erase r ∩ D.hubs=D.forkHubs t := by
    ext i
    simp only [forkHubs,mem_inter,mem_erase]
    exact ⟨fun w => ⟨w.1.2,w.2⟩,fun w => ⟨⟨fun f => p.ne' (D.atHub.mp (f ▸ w.2)).2,w.1⟩,w.2⟩⟩
  rw [← sum_filter,filter_mem_eq_inter,h,sum_const,nsmul_eq_mul,mul_one] at e
  omega

theorem distinct_arms (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (m : t ∈ D.forks 3) (x : u ∈ D.forks 3) (y : t≠u) :
    Disjoint (D.forkHubs t) (D.forkHubs u) := by
  refine disjoint_left.mpr (fun i b c => ?_)
  obtain ⟨w,v⟩ := mem_inter.mp b
  have n : i≠r := fun e => p.ne' (D.atHub.mp (e ▸ v)).2
  exact y (D.root_alone hk a p n x m (mem_inter.mp c).1 w)

theorem arms_count (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (h : 2≤(D.forks 3).card) {n : ℕ} (w : ∀ t ∈ D.forks 3, (D.forkHubs t).card=n) :
    2*n≤D.hubs.card := by
  obtain ⟨t,m,u,x,y⟩ := one_lt_card.mp h
  have sub : D.forkHubs t ∪ D.forkHubs u ⊆ D.hubs := union_subset inter_subset_right inter_subset_right
  have v := card_le_card sub
  rw [card_union_of_disjoint (D.distinct_arms hk a p m x y),w t m,w u x] at v
  omega

end Hex.Honey.World
