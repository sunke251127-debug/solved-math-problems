import OrderedPath
import ForkRigidity

/-! Recover the weights from the number of 13-cell clips once all
regions have zero geometric defect. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


noncomputable def thirteens := univ.filter (fun i => (D.clip i).card=13)

theorem thirteens_eq (hk : 3≤k) (a : Optimal D.A k) : D.thirteens=D.hubs := by
  ext i
  rw [thirteens,mem_filter,and_iff_right (mem_univ _)]
  have u := D.region_list hk a.2.2.1 a.2.2.2 i
  have w := (D.clip_card (D.optimal_compact hk a i)).2
  rw [D.atHub]
  unfold Region.listed at u
  omega

theorem zero_bound (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) :
    (if i ∈ D.hubs then (2:ℤ) else 0)≤D.demand i := by
  split
  next m =>
    obtain ⟨h,f⟩ := D.atHub.mp m
    have w := D.fee_cast hk a i
    rw [demand,h,f]
    omega
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  rw [← D.shared_debit hk l z]
  exact sum_nonneg fun v y => (D.debit_range hk l z (D.at_area.mpr (D.at_joint.mp y).1)).1

theorem quota_bound (hk : 3≤k) (a : Optimal D.A k)
    (d : ∀ i, (D.figures i).D=0) : D.thirteens.card≤(k-3)/4 := by
  rw [D.thirteens_eq hk a]
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have y := sum_le_sum (s:=univ) (fun i _ => D.zero_bound hk a i)
  have v := D.total_demand hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
  rw [D.demand_base] at y
  have := D.area_count_flat hk a d
  omega

theorem quota_rule (hk : 3≤k) (a : Optimal D.A k)
    (d : ∀ i, (D.figures i).D=0) (n : (k-3)/4≤D.thirteens.card) (i : D.Area) :
    if i ∈ D.hubs then D.fee i=0 else (D.figures i).q=6+2*D.fee i := by
  have e := le_antisymm n (D.quota_bound hk a d)
  rw [D.thirteens_eq hk a] at e
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have v := D.total_demand hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
  have z := D.area_count_flat hk a d
  have y : (∑ j, if j ∈ D.hubs then (2:ℤ) else 0) = ∑ j, D.demand j := by
    rw [D.demand_base]
    omega
  have u := (sum_eq_sum_iff_of_le (fun i _ => D.zero_bound hk a i)).mp y i (mem_univ _)
  rw [demand,d] at u
  have := D.fee_cast hk a i
  split
  next m =>
    rw [if_pos m] at u
    have := (D.atHub.mp m).1
    omega
  next m =>
    rw [if_neg m] at u
    omega

end Hex.Honey.World
