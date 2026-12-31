import WheelWorld
import AxisSwap
import SharedFrame

/-! A fixed dock on a fixed terminal identifies the reflection in its chart. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)
variable {F : Chart (D.hue t.val)}

theorem moves_area (v : p.areaMap i=i) {x : Pt} (m : x ∈ i.val) :
    p.g.chart.f x ∈ i.val := by
  have a := p.area i
  rw [v] at a
  exact a.symm ▸ mem_image_of_mem p.g.chart.f m

theorem moves_room (v : p.gateMap t=t) {x : Pt} (m : x ∈ D.room t.val) :
    p.g.chart.f x ∈ D.room t.val := by
  have a := p.room t
  rw [v] at a
  exact a.symm ▸ mem_image_of_mem p.g.chart.f m

theorem dock_fixed (h : D.Trim t) (s : D.Dock i t F)
    (v : p.areaMap i=i) (u : p.gateMap t=t) :
    p.g.chart.f (F.f 0)=F.f 0 := by
  have q : Adj (F.f (0,0)) (F.f (1,0)) := F.adj (by decide +kernel)
  refine (D.sector i).unique_touch (i:=t) (h.small i) ?_ ?_
  · exact in_contact.mpr ⟨p.moves_area v s.pos,_,p.moves_room u s.left,p.g.chart.adj q⟩
  exact in_contact.mpr ⟨s.pos,_,s.left,q⟩

theorem dock_swap (h : D.Trim t) (s : D.Dock i t F)
    (v : p.areaMap i=i) (u : p.gateMap t=t) (w : p.g.mirror=true) :
    ∀ x, p.g.chart.f (F.f x)=F.f (x.2,x.1) := by
  have z := p.dock_fixed h s v u
  refine F.swap_if w z ?_
  intro x m
  rw [← s.pair.two h.slim]
  have d : Adj 0 x ∧ F.f x ∈ D.room t.val := by
    rcases mem_insert.mp m with rfl|r
    · exact ⟨by decide +kernel,s.left⟩
    rw [mem_singleton.mp r]
    exact ⟨by decide +kernel,s.right⟩
  have j := p.g.chart.adj (F.adj d.1)
  rw [z] at j
  exact mem_inter.mpr ⟨mem_nbr.mpr j,p.moves_room u d.2⟩

theorem diagonal (h : D.Trim t) (b : D.Dock i t F)
    (v : p.areaMap i=i) (u : p.gateMap t=t) (w : p.g.mirror=true) (a : p.areaMap j=j)
    {s : Seat} {G} (e : D.Dock j t G) (f : G.f=F.f ∘ s.pose.map) :
    s.1.1=s.1.2 := by
  have z := p.dock_fixed h e a u
  rw [f,Function.comp_apply,Seat.home,p.dock_swap h b v u w] at z
  exact (congrArg Prod.fst (F.inj z)).symm

end Wheel

end Hex.Honey.World
