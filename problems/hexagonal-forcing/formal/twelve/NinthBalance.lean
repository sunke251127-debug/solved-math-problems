import TrineBalance
import PathLeg
import ShortKind

/-! The binary case. Parity forces every joint of a flat leaf to
carry unit weight. Even the ten-port leaves are thus constrained. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem binary_of_no_triples (hk : 3≤k) (a : Optimal D.A k) (d : D.forks 3=∅) :
    D.Binary := by
  intro t
  have v := (D.six_cells hk a.2.2.1 a.2.2.2 t).1
  have h : D.numRegion t≠3 := by
    intro e
    have : t ∈ D.forks 3 := (D.at_fork 3).mpr e
    rw [d] at this
    contradiction
  rw [D.area_card]
  omega

theorem joint_sum_two (hk : 3≤k) (a : Optimal D.A k) (b : D.Binary)
    (p : t ∈ D.joint i) (q : t ∈ D.joint j) (n : i≠j) :
    D.valence i t+D.valence j t=1 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have w := D.terminal_debit hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 t
  rw [D.neighbours_of b p q n,sum_pair n,D.binary_joint b p,debit,debit] at w
  omega

theorem joint_cost_one (hk : 3≤k) (a : Optimal D.A k)
    (p : D.joint i={t}) : 1-D.valence i t=D.demand i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have h := D.shared_debit hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 i
  rwa [p,sum_singleton,debit] at h

theorem joint_cost_two (hk : 3≤k) (a : Optimal D.A k)
    (p : D.joint i={t,u}) (n : t≠u) :
    2-D.valence i t-D.valence i u=D.demand i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have h := D.shared_debit hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 i
  rw [p,sum_pair n,debit,debit] at h
  omega

theorem binary_leaf_flat (hk : 3≤k) (a : Optimal D.A k) (b : D.Binary)
    (p : D.joint i={t}) (d : (D.figures i).D=0) :
    D.valence i t=1 ∧ (D.figures i).q=6+2*D.fee i := by
  have h := D.joint_cost_one hk a p
  have m : t ∈ D.joint i := by simp [p]
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have v := D.debit_range hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
    (D.at_area.mpr (D.at_joint.mp m).1)
  rw [D.binary_joint b m,debit] at v
  rw [demand,← D.fee_cast hk a i] at h
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at z
  constructor <;> omega

theorem hub_only_zero (hk : 3≤k) (a : Optimal D.A k) (b : D.Binary)
    (m : i ∈ D.hubs) (p : D.joint i={t,u}) (ne : t≠u) :
    D.valence i t=0 ∧ D.valence i u=0 ∧ D.StandardHub i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have lim {v} (h : v ∈ D.joint i) : 0≤D.valence i v := by
    have f := D.debit_range hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
      (D.at_area.mpr (D.at_joint.mp h).1)
    rw [D.binary_joint b h,debit] at f
    omega
  have x := lim (v:=t) (by simp [p])
  have y := lim (v:=u) (by simp [p])
  have h := D.joint_cost_two hk a p ne
  rw [demand,← D.fee_cast hk a i,(D.atHub.mp m).1,(D.atHub.mp m).2] at h
  exact ⟨by omega,by omega,(D.standard_away hk a (i:=i) (by omega)).resolve_right
    (fun v => by have := v.1;have := (D.atHub.mp m).1;omega)⟩

theorem nine_ends (a : Optimal D.A 9) :
    (∑ i, (D.figures i).q)=17+Fintype.card D.Area := by
  have l : Lower (OrderStates D.le) 9 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have := (D.side_totals (by decide) l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  have := D.total_ends
  omega

end Hex.Honey.World
