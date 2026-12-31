import BandCheck
import TintAxis

/-! One two-port certificate for each pairing. The same arm can be joined to the two images of the initial socket. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {l z a b c d e f : ℤ} {fixed : Bool} {h r : ℕ}

def Twin (k : ℕ) := Realized k OnlyHalf ∧ Realized k (SingleAxis true)

structure Pairs (fixed : Bool) (A S : Finset Pt) (k h : ℕ) (l z : ℤ) : Prop where
  core : Narrow A l z
  turn : Bundle fixed A [(S,true),(half z S,false)] k h
  mirror : Bundle fixed A [(S,true),(left S,false)] k h

theorem Pairs.yield_both (m : Pairs fixed A S k h l z)
    (p : ArmPrice fixed S X true n) (size : X.card=r) (away : Apart (A \ S) X)
    (w : Bounds X a b c d e f) (check : Tests l z a b c d e f)
    (lo : 1≤k+2*n) (ct : h+2*r=H (k+2*n)) : Twin (k+2*n) := by
  have right : ∀ p ∈ X, 5≤p.1 := fun _ i => le_trans check.1 (w.limits _ i).1
  have r₁ : ArmPrice fixed (half z S) (half z X) false n := by
    have t := p.move (halfPose z)
    have y : IsHalfTurn (halfPose z) := ⟨rfl,rfl⟩
    rw [y.switch] at t
    exact t
  have r₂ : ArmPrice fixed (left S) (left X) false n := p.move leftPose
  have x₁ := attach_pair m.turn p r₁ size
    ((card_image_of_injective _ (halfPose z).injective).trans size) away
    (strip (g:=halfPose z) m.core.sym.2 away) (right_separate right (half_out w check.1 _))
  have x₂ := attach_pair m.mirror p r₂ size
    ((card_image_of_injective _ leftPose.injective).trans size) away
    (strip (g:=leftPose) m.core.sym.1 away) (right_separate right (left_out w check.1))
  exact ⟨⟨_,x₁.close lo ct,m.core.turn w check⟩,⟨_,x₂.close lo ct,⟨(m.core.single w check).1,leftPose,rfl,rfl,by
    change along A X=left (along A X)
    rw [along,left_union,m.core.sym.1,left_both]⟩⟩⟩

end Hex.Honey.FourArms
