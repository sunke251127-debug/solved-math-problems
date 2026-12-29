import PinnedAxis
import OneMirror
import PortDegrees

/-! Odd joint degree forces a fixed contact unless the motion is already impossible. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem fixed_joint (v : p.areaMap i=i) (z : (D.joint i).card%2=1) :
    ∃ t ∈ D.joint i, p.gateMap t=t := by
  by_contra! w
  have e : 2 ∣ (D.joint i).card := by
    apply paired_card p.gate_action _ w
    intro t m
    have b := place_joint p.keep (p.area i) m
    rwa [v] at b
  omega

theorem pin_of_port (hk : 3≤k) (a : Optimal D.A k) (z : p.g.mirror=true)
    (c : (!tint p.g.turn)=false) (v : p.areaMap i=i)
    (u : p.gateMap t=t) (n : t ∈ D.split.neighbors i) : Pinned (D.clip i) := by
  have w := p.area i
  have y := p.room t
  rw [v] at w
  rw [u] at y
  obtain ⟨x,m,l⟩ := (D.sector i).chosen (i:=t) n
  have b : x ∈ contact i.val (D.room t.val) := (D.sector i).tag_eq.mpr ⟨m,l⟩
  have h : p.g.chart.f x=x := by
    apply (D.sector i).unique_touch (i:=t) (D.optimal_compact hk a i) _ b
    obtain ⟨_,q,r,d⟩ := in_contact.mp b
    refine in_contact.mpr ⟨?_,p.g.chart.f q,?_,p.g.chart.adj d⟩
    · change p.g.chart.f x ∈ i.val
      exact w.symm ▸ mem_image_of_mem _ m
    change p.g.chart.f q ∈ D.room t.val
    exact y.symm ▸ mem_image_of_mem _ r
  have r := place_clip_eq p.keep w
  rw [funext p.g.action] at h r
  exact ⟨p.g,z,c,r,x,mem_union_left _ m,h⟩

end Wheel

end Hex.Honey.World
