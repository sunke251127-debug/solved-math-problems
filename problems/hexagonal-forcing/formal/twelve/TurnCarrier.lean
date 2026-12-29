import RangeClasses

/-! A change of grid coordinates conjugates a rotation to the same angle, with its sign reversed for an indirect chart. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

def Pose.adjust (g : Pose) (j : I) : I := if g.mirror then -j else j

def Pose.carried (g h : Pose) : Pose :=
  ⟨g.map h.center-Chart.rot (g.adjust h.turn) g.center,g.adjust h.turn,false⟩

theorem Pose.carried_map (u : h.mirror=false) (g : Pose) :
    (g.carried h).map ∘ g.map=g.map ∘ h.map := by
  let p := g.carried h
  have d (x) : (p.chart.comp g.chart).d x=(g.chart.comp h.chart).d x := by
    change p.chart.d (g.chart.d x)=g.chart.d (h.chart.d x)
    rw [direction,direction,direction,direction,u]
    exact (by decide +kernel : ∀ (b : Bool) (i j x : I),
      bearing false (if b then -j else j) (bearing b i x)=
        bearing b i (bearing false j x)) g.mirror g.turn h.turn x
  have z : (p.chart.comp g.chart).f 0=(g.chart.comp h.chart).f 0 := by
    change p.chart.f (g.chart.f 0)=g.chart.f (h.chart.f 0)
    rw [home_point,home_point,action,action]
    change g.map h.center-Chart.rot (g.adjust h.turn) g.center+
      Chart.rot (g.adjust h.turn) g.center=g.map h.center
    exact sub_add_cancel _ _
  have e := Chart.same_map _ _ z (d 0) (d 1)
  funext x
  have w := congrFun e x
  change p.chart.f (g.chart.f x)=g.chart.f (h.chart.f x) at w
  rw [action,action,action,action] at w
  exact w

theorem Pose.carried_keeps (u : h.mirror=false) (q : A=A.image h.map) (g : Pose) :
    A.image g.map=(A.image g.map).image (g.carried h).map := by
  rw [image_image,carried_map u,← image_image,← q]

theorem Congruent.take_half (h : Congruent A B) (p : Twofold A) : Twofold B := by
  obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp h
  obtain ⟨r,⟨u,t⟩,e⟩ := p
  refine ⟨g.carried r,⟨rfl,?_⟩,Pose.carried_keeps u e g⟩
  change g.adjust r.turn=3
  rw [t,Pose.adjust]
  cases g.mirror <;> decide

theorem Congruent.take_third (h : Congruent A B) (p : Threefold A) : Threefold B := by
  obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp h
  obtain ⟨r,⟨u,t⟩,e⟩ := p
  refine ⟨g.carried r,⟨rfl,?_⟩,Pose.carried_keeps u e g⟩
  change g.adjust r.turn=2 ∨ g.adjust r.turn=4
  unfold Pose.adjust
  rcases t with t|t <;> rw [t] <;> cases g.mirror <;> decide

end Hex.Honey
