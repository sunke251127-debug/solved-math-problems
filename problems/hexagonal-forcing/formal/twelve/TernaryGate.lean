import FrozenFrame
import Junctions
import SharedFrame
import StaticNumbers

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

noncomputable def losses : Finset (D.Area × D.Gate) :=
  univ.filter fun p => p.1 ∈ D.adjacentAreas p.2 ∧ D.valence p.1 p.2<0

theorem loss_iff : (i,t) ∈ D.losses ↔ i ∈ D.adjacentAreas t ∧ D.valence i t<0 := by
  simp [losses]

theorem valence_same (E : World) (e : D.A=E.A) (i : D.Area) (t : D.Gate) :
    E.valence (D.areaEquiv E e i) (D.gateEquiv E e t)=D.valence i t := by
  change E.weight (E.hue (D.blockEquiv E e t.val)) (D.areaEquiv E e i) (D.blockEquiv E e t.val)=_
  rw [D.intrinsic_hue,D.intrinsic_weight]
  rfl

theorem losses_same (E : World) (e : D.A=E.A) : D.losses.card=E.losses.card := by
  refine card_equiv (Equiv.prodCongr (D.areaEquiv E e) (D.gateEquiv E e)) ?_
  rintro ⟨i,t⟩
  change _ ↔ (D.areaEquiv E e i,D.gateEquiv E e t) ∈ E.losses
  rw [D.loss_iff,E.loss_iff,D.adjacent_iff,D.valence_same]

theorem forks_same (E : World) (e : D.A=E.A) (q : ℕ) :
    (D.forks q).card=(E.forks q).card := by
  refine card_equiv (D.gateEquiv E e) (fun t => ?_)
  rw [D.at_fork,E.at_fork,D.region_number]

theorem ternary_root (hk : 3≤k) (a : Optimal D.A k) (m : t ∈ D.forks 3) :
    ∃ r, 0<(D.figures r).D ∧ t ∈ D.joint r := by
  have d := (D.at_fork 3).mp m
  have f := (D.six_cells hk a.2.2.1 a.2.2.2 t).2.2.2.1 d.ge
  obtain ⟨r,x⟩ := card_pos.mp (show 0 < (D.adjacentAreas t ∩ D.positiveRegions).card by omega)
  obtain ⟨p,q⟩ := mem_inter.mp x
  exact ⟨r,(mem_filter.mp q).2,D.at_joint.mpr ⟨D.at_area.mp p,by omega⟩⟩

theorem root_cost (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D) :
    2≤D.fee r ∧ D.fee r≤(k-3)%4 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have w := (D.gap_rule hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 r).2.1 p
  have := D.fee_rest hk a r
  have := D.fee_cast hk a r
  omega

theorem positive_unique (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (v : 0<(D.figures i).D) : i=r := by
  by_contra n
  have h := (D.root_cost hk a p).1
  have e := (D.root_cost hk a v).1
  have := D.fee_cast hk a r
  have := D.fee_cast hk a i
  have := D.large_fee hk a (r:=r) (by omega) n
  omega

theorem root_near (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D) :
    D.forks 3 ⊆ D.joint r := by
  intro t m
  obtain ⟨i,v,h⟩ := D.ternary_root hk a m
  exact D.positive_unique hk a p v ▸ h

theorem root_alone (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (v : i≠r) (x : t ∈ D.forks 3) (y : u ∈ D.forks 3)
    (b : i ∈ D.adjacentAreas t) (d : i ∈ D.adjacentAreas u) : u=t :=
  D.shared_gate v (D.at_area.mp b) (D.at_joint.mp (D.root_near hk a p x)).1
    (D.at_area.mp d) (D.at_joint.mp (D.root_near hk a p y)).1

theorem loss_arity (hk : 3≤k) (a : Optimal D.A k) (b : (i,t) ∈ D.losses) :
    t ∈ D.forks 3 ∧ D.valence i t= -1 ∧ t ∈ D.joint i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨m,g⟩ := D.loss_iff.mp b
  obtain ⟨w,v,_⟩ := (D.edge_weight hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 m).2.2.2 g
  exact ⟨(D.at_fork 3).mpr v,w,D.at_joint.mpr ⟨D.at_area.mp m,by omega⟩⟩

end Hex.Honey.World
