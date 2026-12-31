import TurnCarrier
import TintAxis

/-! Conjugating a reflection by any grid motion preserves its action on the colour classes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

def Pose.axisImage (g h : Pose) : Pose :=
  let j := g.turn+g.turn+g.adjust h.turn
  ⟨g.map h.center-Chart.rot j (g.center.2,g.center.1),j,true⟩

theorem Pose.axis_colour (g h : Pose) : tint (g.axisImage h).turn=tint h.turn :=
  (by decide +kernel : ∀ (a : Bool) (i j : I),
    tint (i+i+(if a then -j else j))=tint j) g.mirror g.turn h.turn

theorem Pose.axis_map (u : h.mirror=true) (g : Pose) :
    (g.axisImage h).map ∘ g.map=g.map ∘ h.map := by
  let p := g.axisImage h
  have d (x) : (p.chart.comp g.chart).d x=(g.chart.comp h.chart).d x := by
    change p.chart.d (g.chart.d x)=g.chart.d (h.chart.d x)
    rw [direction,direction,direction,direction,u]
    exact (by decide +kernel : ∀ (b : Bool) (i j x : I),
      bearing true (i+i+(if b then -j else j)) (bearing b i x)=
        bearing b i (bearing true j x)) g.mirror g.turn h.turn x
  have z : (p.chart.comp g.chart).f 0=(g.chart.comp h.chart).f 0 := by
    change p.chart.f (g.chart.f 0)=g.chart.f (h.chart.f 0)
    rw [home_point,home_point,action,action]
    let v := Chart.rot (g.turn+g.turn+g.adjust h.turn) (g.center.2,g.center.1)
    change g.map h.center-v+v=g.map h.center
    exact sub_add_cancel _ _
  have e := Chart.same_map _ _ z (d 0) (d 1)
  funext x
  have w := congrFun e x
  change p.chart.f (g.chart.f x)=g.chart.f (h.chart.f x) at w
  rw [action,action,action,action] at w
  exact w

theorem Congruent.take_axis {s : Bool} (h : Congruent A B) (p : AxisSign s A) :
    AxisSign s B := by
  obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp h
  obtain ⟨r,u,t,e⟩ := p
  refine ⟨g.axisImage r,rfl,by rw [Pose.axis_colour,t],?_⟩
  rw [image_image,Pose.axis_map u,← image_image,← e]

end Hex.Honey
