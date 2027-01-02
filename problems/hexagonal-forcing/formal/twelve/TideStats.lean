import TideIntegral
import RoomTally

/-! Two totals of the directed histogram expose the defect and the number of negative incidences. The second is the sum of the absolute weights. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

noncomputable def entries (A : Finset Pt) : ℤ := meter A (fun _ => 1)
noncomputable def regular (A : Finset Pt) : ℤ := meter A (fun m => if stamp m%2=1 then 0 else 1)

theorem entries_eq (hk : 3≤k) (a : Optimal D.A k) :
    entries D.A=2*(k:ℤ)+2*(((k-3)/4:ℕ):ℤ)+((∑ i,(D.figures i).D : ℕ):ℤ) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have u := (D.side_totals hk l z).1
  have v := D.count_areas hk l z
  have r := D.total_ends
  rw [← D.all_links] at r
  change (∑ t,D.numRegion t)+1=_ at r
  rw [entries,change_meter hk a _ (fun _ _ => 1) (fun _ _ _ _ _ => rfl)]
  simp only [sum_const,nsmul_eq_mul,mul_one,D.area_card,← Nat.cast_sum]
  omega

theorem losses_count (D : World) :
    (∑ t, ∑ i ∈ D.adjacentAreas t, if D.valence i t<0 then (1:ℤ) else 0)=
      (D.losses.card:ℤ) := by
  rw [World.losses,count_sum,Nat.cast_sum,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [World.adjacentAreas,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [D.at_area,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_and]
  split_ifs <;> rfl

theorem regular_eq (hk : 3≤k) (a : Optimal D.A k) :
    regular D.A=2*(k:ℤ)+2*(D.losses.card:ℤ) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  obtain ⟨q,x,y⟩ := D.side_totals hk l z
  rw [regular,change_meter hk a _ (fun i t =>
    D.valence i t+2*(if D.valence i t<0 then 1 else 0)) ?_]
  · simp only [sum_add_distrib,← mul_sum,D.valence_total (D.separated (by omega) l) x y,
      sum_const,nsmul_eq_mul,mul_one,card_univ,q,Nat.cast_mul,Nat.cast_ofNat,losses_count]
  rintro i t m n ⟨R,S,c,rfl⟩
  obtain ⟨_,u,v,_⟩ := D.edge_weight hk l z m
  simp only [D.stamp_zero hk a m c]
  split_ifs <;> omega

end Shores

end Hex.Honey
