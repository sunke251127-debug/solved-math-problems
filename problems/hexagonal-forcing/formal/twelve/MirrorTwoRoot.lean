import NinthBalance
import TrineParity
import MirrorFence

/-! A preserving mirror fixing a two-port area fixes both its incident gates. In a binary incidence tree this is impossible because a neighbour on the other side of a shared gate would be fixed as well. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem two_pinned (hk : 3≤k) (a : Optimal D.A k) (c : (!tint p.g.turn)=false)
    (f : p.areaMap i=i) (q : (D.figures i).q=2) (b : t ∈ D.split.neighbors i) :
    p.gateMap t=t := by
  obtain ⟨u,m,h⟩ := D.port_each true i
  have v := p.port m
  rw [f] at v
  have g : p.gateMap u=u := by
    refine Subtype.ext ?_
    exact card_le_one.mp (D.two_port_card hk a q true).le _
      (D.atPort.mpr ⟨(D.near ..).mpr v,p.start_image c h⟩) _
      (D.atPort.mpr ⟨(D.near ..).mpr m,h⟩)
  by_cases w : t=u
  · rwa [w]
  have d : p.gateMap t≠u := fun e => w (p.gate_action.injective (e.trans g.symm))
  have r := p.port b
  rw [f] at r
  have l : ((D.split.neighbors i).erase u).card≤1 := by
    rw [card_erase_of_mem (show u ∈ D.split.neighbors i from m)]
    change (D.figures i).q-1≤1
    omega
  exact card_le_one.mp l _ (mem_erase.mpr ⟨d,r⟩) _ (mem_erase.mpr ⟨w,b⟩)

theorem no_binary_pin (hk : 3≤k) (a : Optimal D.A k) (z : p.g.mirror=true)
    (b : p.areaMap i=i) (d : D.Binary) (u : p.gateMap t=t)
    (m : t ∈ D.joint i) : False := by
  have w := D.at_area.mpr (D.at_joint.mp m).1
  have l := (D.at_joint.mp m).2
  have h : ((D.adjacentAreas t).erase i).card=1 := by
    rw [card_erase_of_mem w]
    have j := d t
    rw [D.area_card] at j ⊢
    omega
  obtain ⟨j,r⟩ := card_pos.mp (show 0<((D.adjacentAreas t).erase i).card by omega)
  obtain ⟨n,v⟩ := mem_erase.mp r
  have o := p.port (D.at_area.mp v)
  rw [u] at o
  have g : p.areaMap j≠i := fun e => n (p.area_action.injective (e.trans b.symm))
  exact n (p.one_region hk a z b
    (card_le_one.mp h.le _ (mem_erase.mpr ⟨g,D.at_area.mpr o⟩) _ r))

theorem two_forces_triple (hk : 3≤k) (a : Optimal D.A k) (z : p.g.mirror=true)
    (c : (!tint p.g.turn)=false) (b : p.areaMap i=i)
    (q : (D.figures i).q=2) : (D.forks 3).Nonempty := by
  by_contra! w
  have d := D.binary_of_no_triples hk a w
  have h := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at h
  have r := D.trine_populations hk a (r:=i) (by omega)
  obtain ⟨t,m⟩ := D.joint_exists (by omega) i
  exact p.no_binary_pin hk a z b d (p.two_pinned hk a c b q (D.at_joint.mp m).1) m

end Wheel

end Hex.Honey.World
