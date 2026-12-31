import HubShapes
import TrineCore

/-! At the four-port positive region with two ternary terminals, every shared incident terminal leads only to ordinary hubs. This applies to binary terminals as well. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Seat
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

structure FourRoot (r : D.Area) : Prop where
  pos : 0<(D.figures r).D
  size : (D.figures r).q=4
  rank : (D.forks 3).card=2

theorem four_remote (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (w : t ∈ D.joint r) (n : i≠r) (m : t ∈ D.split.neighbors i) : i ∈ D.hubs := by
  obtain ⟨_,_,_,_,d,b,_⟩ := D.double_profile trine_tables hk a p.pos p.rank.ge
  have f := (D.fork_bound trine_tables hk a p.pos).2 p.rank.ge
  have full : D.fee r=(k-3)%4 := b.trans f.2.2.2.symm
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have x := D.at_area.mpr (D.at_joint.mp w).1
  have c := D.debit_subset hk a (singleton_subset_iff.mpr w)
  rw [sum_singleton,demand,← D.fee_cast hk a,b,d,p.size] at c
  have y := D.terminal_debit hk l z t
  rw [← add_sum_erase _ _ x] at y
  let F := (D.adjacentAreas t).erase r
  have len : F.card=D.numRegion t-1 := (card_erase_of_mem x).trans (by rw [D.area_card])
  have eq (j) (e : j ∈ F) : D.debit j t=(if j ∈ D.hubs then 1 else 0) :=
    D.full_arm hk a p.pos full (mem_erase.mp e).1 (mem_erase.mp e).2 (D.at_joint.mp w).2
  have R : i ∈ F := mem_erase.mpr ⟨n,D.at_area.mpr m⟩
  by_contra g
  have small : (∑ j ∈ F, D.debit j t)<∑ _j ∈ F, (1:ℤ) := by
    apply sum_lt_sum
    · intro j e
      rw [eq j e]
      split <;> decide
    exact ⟨i,R,by rw [eq i R,if_neg g];decide⟩
  rw [sum_const,nsmul_eq_mul,mul_one,len] at small
  unfold F at small
  have := (D.at_joint.mp w).2
  omega

theorem opposing_dock (hk : 3≤k) (a : Optimal D.A k) (x : i ∈ D.hubs)
    (m : t ∈ D.split.neighbors i) :
    ∃ c, ∃ F : Chart c, D.clip i=hubCells.toFinset.image F.f ∧ D.Display i t F postA := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨u,h,b⟩ := D.port_each (!D.hue t.val) i
  have e := (D.side_eq (D.separated (by omega) l) (D.gate u)).mp b
  obtain ⟨_,c,F,_,y,d,_⟩ := D.hub_form hk a x m h (by rw [e];cases D.hue t.val <;> decide)
  exact ⟨c,F,y,d⟩

end World
end Hex.Honey
