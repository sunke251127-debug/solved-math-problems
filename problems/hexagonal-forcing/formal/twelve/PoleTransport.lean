import AxialMarks

/-! Conjugate the mirror to the local chart of the positive region. Its fixed marks may lie outside the clipped region. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow

theorem fixed_marks {L : List Pt} {c : Bool} {F : Chart c}
    (v : L ∈ grid4) (m : g.mirror=true) (s : (!tint g.turn)=false)
    (w : A=A.image g.map) (e : A=L.toFinset.image F.f) :
    inspect3 L poleMarks=true ∧ ∀ x ∈ poleMarks, g.map (F.f x)=F.f x := by
  obtain ⟨d,b⟩ := F.inverse.poses
  have a : L.toFinset=A.image d.map := by
    rw [← b,e,image_image]
    simp [Function.comp_def,F.undo]
  have h : L.toFinset=L.toFinset.image (d.axisImage g).map := by
    rw [a,image_image,Pose.axis_map m,← image_image,← w]
  obtain ⟨y,z⟩ := pole_marks v rfl (by rw [Pose.axis_colour,s]) h
  refine ⟨y,fun x i => d.injective ?_⟩
  have u : d.map (F.f x)=x := by rw [← b,F.undo]
  exact (congrFun (Pose.axis_map m d) (F.f x)).symm.trans (by
    rw [Function.comp_apply,u,z x i])

end Hex.Honey
