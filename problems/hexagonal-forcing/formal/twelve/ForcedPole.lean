import MirrorTwoRoot
import MirrorEight
import TiltEight
import MirrorRemainder

/-! A preserving reflection at order one modulo eight, above the one-cell case, forces a ternary terminal. The only possible fixed region has two ports. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem odd_axis_root (hk : 3≤k) (a : Optimal D.A k) (u : k%8=1)
    (z : p.g.mirror=true) (c : (!tint p.g.turn)=false) :
    ∃ i, p.areaMap i=i ∧ (D.figures i).q=2 := by
  have w := D.optimal_options hk a.2.2.1 a.2.2.2
  unfold candidate at w
  rw [show (k-3)%4=2 by omega,Options] at w
  have h : D.qty 0%2=1 ∨ D.qty 8%2=1 ∨ D.qty 2%2=1 := by
    rcases w with w|w|w|w|w|w <;> omega
  rcases h with h|h|h
  · obtain ⟨i,v,t⟩ := p.odd_tag hk a h
    have f : i ∈ D.hubs := by
      have y := D.region_list hk a.2.2.1 a.2.2.2 i
      unfold Region.listed at y
      unfold tag at t
      apply D.atHub.mpr
      split at t <;> omega
    have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
    have r := p.outside_even hk a z c v
    rw [D.two_ports (D.separated (by omega) l) true f] at r
    omega
  · obtain ⟨i,v,t⟩ := p.odd_tag hk a h
    have f : (D.figures i).q=8 ∧ (D.figures i).D=0 := by
      have y := D.region_list hk a.2.2.1 a.2.2.2 i
      unfold Region.listed at y
      unfold tag at t
      split at t <;> omega
    have r := p.outside_even hk a z c v
    rw [p.mirror_eight mirror_eights hk a f.1 f.2 v z true] at r
    omega
  obtain ⟨i,v,t⟩ := p.odd_tag hk a h
  refine ⟨i,v,?_⟩
  unfold tag at t
  split at t <;> omega

theorem compelled (hk : 3≤k) (a : Optimal D.A k) (u : k%8=1)
    (z : p.g.mirror=true) (c : (!tint p.g.turn)=false) :
    (D.forks 3).Nonempty := by
  obtain ⟨i,v,q⟩ := p.odd_axis_root hk a u z c
  exact p.two_forces_triple hk a z c v q

end Wheel

end Hex.Honey.World
