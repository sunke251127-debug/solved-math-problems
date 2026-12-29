import MirrorAxis

/-! The three lines of cells through the centre are intrinsic under changes of grid coordinates. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

variable {x y : Pt}

def OnRay (z : Pt) := z.1=0 ∨ z.2=0 ∨ z.1+z.2=0

instance (z : Pt) : Decidable (OnRay z) := by unfold OnRay; infer_instance

theorem OnRay.move (a : OnRay (y-x)) (g : Pose) :
    OnRay (g.map y-g.map x) := by
  have r : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases r g.turn with b|b|b|b|b|b <;> cases e : g.mirror <;>
    simp [OnRay,Pose.map,Chart.rot,b,e] at a ⊢ <;> omega

theorem OnRay.chart {c : Bool} (a : OnRay (y-x)) (F : Chart c) :
    OnRay (F.f y-F.f x) := by
  obtain ⟨g,w⟩ := F.poses
  rw [w]
  exact a.move g

theorem OnRay.orbit (a : OnRay (y-x)) (u : Triangular g) (w : h.mirror=true)
    (r : (!tint h.turn)=true) (b : g.map x=x) (d : h.map x=x) :
    h.map y=y ∨ h.map (g.map y)=g.map y ∨
      h.map (g.map (g.map y))=g.map (g.map y) := by
  have t : ∀ i : I, (!tint i)=true → i=1 ∨ i=3 ∨ i=5 := by decide
  obtain ⟨v,i|i⟩ := u <;> rcases t _ r with j|j|j <;>
    simp [OnRay,Pose.map,Chart.rot,i,j,v,w,Prod.ext_iff] at a b d ⊢ <;> omega

end Hex.Honey
