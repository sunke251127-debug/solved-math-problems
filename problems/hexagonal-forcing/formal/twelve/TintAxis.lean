import RangeClasses

/-! A mirror fixes or exchanges the two vertex colours. This refines the ordinary one-mirror type. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

def AxisSign (swap : Bool) (A : Finset Pt) :=
  ∃ g : Pose, g.mirror=true ∧ (!tint g.turn)=swap ∧ A=A.image g.map

def SingleAxis (swap : Bool) (A : Finset Pt) := Unturned A ∧ AxisSign swap A

theorem AxisSign.mirror {s : Bool} (w : AxisSign s A) : ParityMotion true A A := by
  obtain ⟨g,v,_,e⟩ := w
  exact ⟨g,v,e⟩

theorem SingleAxis.forget {s : Bool} (w : SingleAxis s A) : OnlyMirror A :=
  ⟨w.1,w.2.mirror⟩

theorem TwoAxes.both_signs (p : TwoAxes A) (s : Bool) : AxisSign s A := by
  obtain ⟨⟨g,u,x⟩,h,v,y⟩ := p
  obtain ⟨z,t,d,f⟩ := u.other v
  by_cases m : (!tint h.turn)=s
  · exact ⟨h,v,m,y⟩
  have r : tint h.turn=s :=
    (by decide : ∀ a b : Bool, (!a)≠b → a=b) _ _ m
  refine ⟨z,t,f.trans r,?_⟩
  rw [d,← image_image,← y,← x]

end Hex.Honey
