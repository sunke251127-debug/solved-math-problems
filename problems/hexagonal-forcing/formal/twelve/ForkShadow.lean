import WheelWorld
import ClipBorder
import TrineRead

/-! A cell in the terminal or in the truncation of either incident branch determines the gate, independently of the corner used to read it. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

def Shadow3 (r : D.Area) (t : D.Gate) (x : Pt) : Prop :=
  x ∈ D.room t.val ∨ ∃ i, i≠r ∧ t ∈ D.split.neighbors i ∧ x ∈ D.clip i

theorem read_shadow3 {x : Pt} (w : t ∈ D.split.neighbors r) (b : D.Shadow3 r t x) :
    D.pointer3 r x=t.val := by
  rcases b with h|⟨i,n,m,z⟩
  · unfold pointer3
    rw [D.room_label (t:=t) h (has_corner x 0)]
    exact D.route_self ((D.near ..).mpr w)
  have l := D.clip_label (i:=i) (mem_verts.mpr ⟨_,z,has_corner x 0⟩)
  have e := (D.retract r (fun v => decide (v=t.val))).2 i n _ l _ ((D.near ..).mpr m)
  change decide (D.pointer3 r x=t.val)=decide (D.route r t.val=t.val) at e
  rw [D.route_self ((D.near ..).mpr w)] at e
  simpa using e

namespace Wheel
variable {D} (p : D.Wheel)

theorem move_shadow3 {x : Pt} (h : D.Shadow3 r t x) :
    D.Shadow3 (p.areaMap r) (p.gateMap t) (p.g.chart.f x) := by
  rcases h with y|⟨i,n,m,z⟩
  · left
    rw [p.room]
    exact mem_image_of_mem _ y
  right
  refine ⟨p.areaMap i,fun b => n (p.area_action.injective b),p.port m,?_⟩
  rw [place_clip_eq p.keep (p.area i)]
  exact mem_image_of_mem _ z

theorem shadow_fix {x : Pt} (u : p.areaMap r=r) (w : t ∈ D.split.neighbors r)
    (b : D.Shadow3 r t x) (h : p.g.map x=x) : p.gateMap t=t := by
  have y := p.move_shadow3 b
  have v := p.port w
  rw [u] at v y
  rw [p.g.action,h] at y
  exact Subtype.ext ((D.read_shadow3 v y).symm.trans (D.read_shadow3 w b))

end Wheel

end Hex.Honey.World
