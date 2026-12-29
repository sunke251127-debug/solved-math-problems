import KeepSource
import PairRanks
import Sextet
import JoinPanel

/-! An even mirror is impossible at orders zero and seven modulo eight. In both cases a fixed area has the wrong source parity. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem odd_tag (hk : 3≤k) (a : Optimal D.A k) {b : ℕ} (h : D.qty b%2=1) :
    ∃ i, p.areaMap i=i ∧ D.tag i=b := by
  by_contra! u
  rw [D.qty_card] at h
  have m : 2 ∣ (univ.filter (fun i => D.tag i=b)).card := by
    apply paired_card p.area_action
    · intro i v
      exact mem_filter.mpr ⟨mem_univ _,(p.preserves_tag hk a i).trans (mem_filter.mp v).2⟩
    intro i v t
    exact u i t (mem_filter.mp v).2
  omega

theorem exclude_seven (hk : 3≤k) (a : Optimal D.A k) (v : p.g.mirror=true)
    (c : (!tint p.g.turn)=false) : k%8≠7 := by
  intro g
  have w := D.optimal_options hk a.2.2.1 a.2.2.2
  unfold candidate at w
  rw [show (k-3)%4=0 by omega,Options] at w
  have h : D.qty 0%2=1 := by omega
  obtain ⟨i,u,t⟩ := p.odd_tag hk a h
  have f : i ∈ D.hubs := by
    have y := D.region_list hk a.2.2.1 a.2.2.2 i
    unfold Region.listed at y
    unfold tag at t
    apply D.atHub.mpr
    split at t <;> omega
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have r := p.outside_even hk a v c u
  rw [D.two_ports (D.separated (by omega) l) true f] at r
  omega

theorem exclude_zero (hk : 3≤k) (a : Optimal D.A k) (v : p.g.mirror=true)
    (c : (!tint p.g.turn)=false) : k%8≠0 := by
  intro g
  have w := D.optimal_options hk a.2.2.1 a.2.2.2
  unfold candidate at w
  rw [show (k-3)%4=1 by omega,Options] at w
  have h : D.qty 6%2=1 := by rcases w with w|w <;> omega
  obtain ⟨i,u,t⟩ := p.odd_tag hk a h
  have f : (D.figures i).q=6 ∧ (D.figures i).D=0 := by
    have y := D.region_list hk a.2.2.1 a.2.2.2 i
    unfold Region.listed at y
    unfold tag at t
    split at t <;> omega
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have r := p.outside_even hk a v c u
  rw [D.six_split (D.separated (by omega) l) (D.optimal_compact hk a i) f.1 f.2 true] at r
  omega

end Wheel

end Hex.Honey.World
