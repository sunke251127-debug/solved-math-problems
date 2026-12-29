import TrineRead
import TrineTwo
import GridRun4
import GridRun5
import GridRun7

/-! A uniform bound independent of the number of regions. -/
namespace Hex.Honey.World
open Grow Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {r : D.Area} {k : ℕ}

structure TrineTables : Prop where
  rooms : germs.all (trineStep tripods)=true
  four : OnStock (TrineBound 2) grid4
  five : OnStock (TrineBound 1) grid5
  seven : OnStock (TrineBound 1) grid7

theorem demand_pos (hk : 3≤k) (a : Optimal D.A k) (r : D.Area) : 0≤D.demand r := by
  have v := D.debit_subset hk a (empty_subset (D.joint r))
  rwa [sum_empty] at v

theorem fork_bound (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) :
    (D.forks 3).card ≤ 2 ∧ (2≤(D.forks 3).card →
      ((D.figures r).q=2 ∨ (D.figures r).q=4) ∧ (D.figures r).D=2 ∧
      D.fee r=3 ∧ (k-3)%4=3) := by
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  have c := D.root_cost hk a p
  have y : (D.figures r).q=2 ∨ (D.figures r).q=4 ∨
      (D.figures r).q=5 ∨ (D.figures r).q=7 := by omega
  rcases y with q|q|q|q
  · have b := D.fork_two_root hk a p q
    exact ⟨b.1,fun m => ⟨.inl q,by omega,b.2 m⟩⟩
  · have b := D.bound_ears T.rooms hk a p
      (D.matched_loose hk a q (by omega) (by decide) loose2 gridRun4) T.four
    have h := D.demand_pos hk a r
    rw [demand,← D.fee_cast hk a] at h
    exact ⟨b,fun _ => ⟨.inr q,by omega,by omega,by omega⟩⟩
  · have b := D.bound_ears T.rooms hk a p
      (D.matched_loose hk a q (by omega) (by decide) loose3 gridRun5) T.five
    omega
  have b := D.bound_ears T.rooms hk a p
    (D.matched_loose hk a q (by omega) (by decide) loose6 gridRun7) T.seven
  omega

theorem limited_triples (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k) :
    (D.forks 3).card≤2 ∧ ((D.forks 3).card=2 → 14≤k ∧ k%4=2) ∧
    (k%4=1 → (D.forks 3).card≤1) := by
  by_cases n : (D.forks 3).Nonempty
  · obtain ⟨t,m⟩ := n
    obtain ⟨r,p,_⟩ := D.ternary_root hk a m
    have := D.fork_bound T hk a p
    have := D.two_forks_min hk a
    omega
  rw [not_nonempty_iff_eq_empty.mp n,card_empty]
  omega

end Hex.Honey.World
