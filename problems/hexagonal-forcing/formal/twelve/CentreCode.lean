import MedianUnique

/-! A buffered central clip is intrinsic, independently of the chosen perfect matching and all rotations or reflections. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {c : Bool} {F : Chart c}


open World

def BalancedClip (A B : Finset Pt) : Prop :=
  Buffered A B ∧ ∃ D : World, D.A=A ∧ ∃ i : D.Area, D.clip i=B

theorem BalancedClip.move (x : BalancedClip A B) (y : BalancedClip X Y) (e : X=A.image F.f) :
    Y=B.image F.f := by
  obtain ⟨h,D,rfl,i,rfl⟩ := x
  obtain ⟨l,E,rfl,j,rfl⟩ := y
  obtain ⟨t,u⟩ := place_area (D:=D) (E:=E) e i
  have w := place_clip_eq e u
  have z := h.map F
  rw [← e,← w] at z
  rw [E.balanced_unique l z,w]

theorem BalancedClip.recognize (x : BalancedClip A B) {D : World}
    {i : D.Area} (e : D.A=A) (z : Buffered D.A (D.clip i)) : D.clip i=B := by
  subst A
  have t : D.A=D.A.image (Pose.mk 0 0 false).chart.f := by
    rw [funext (Pose.mk 0 0 false).action]
    change D.A=D.A.image (fun p => (0:Pt)+p)
    simp
  have r := x.move (X:=D.A) (Y:=D.clip i) ⟨z,D,rfl,i,rfl⟩ t
  rw [funext (Pose.mk 0 0 false).action] at r
  change D.clip i=B.image (fun p => (0:Pt)+p) at r
  simpa using r

end Hex.Honey
