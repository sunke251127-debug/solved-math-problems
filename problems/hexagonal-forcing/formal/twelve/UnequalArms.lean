import DeepPair

/-! The right arm grows. For an empty extension or the shortest base we use the second of two different 22-cell left arms. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {z i j : ℤ}

def LeftChoice (z i j : ℤ) (n : ℕ) :=
  ((n=0 ∨ z=0) ∧ i= -7 ∧ j= -2) ∨ (1≤n ∧ 0<z ∧ i= -8 ∧ j= -1)

theorem uneven (m : Narrow A (-2) z) (q : Zone k z)
    (u : Reach Y z n) (v : Bounds Z i (-1) j 3 (-7) 0) (s : LeftChoice z i j n) :
    TrivialStabilizer (A ∪ (Y ∪ Z)) := by
  unfold Zone at q
  unfold Reach at u
  unfold LeftChoice at s
  have b : Bounds (A ∪ (Y ∪ Z)) i (12+11*n) (min (-2) (z-3))
      (max (z+2) (max (z+1+2*n) 3)) (-7) (z+11+13*n) := by
    convert m.bound.join (u.join v) using 1 <;> omega
  apply b.skew
  · exact ⟨by omega,by omega,by omega⟩
  omega

structure Other (Z : Finset Pt) (z i j : ℤ) : Prop where
  free : Limb (half z (socket 3 z)) Z false 3
  size : Z.card=22
  endpt : Bounds Z i (-1) j 3 (-7) 0

theorem Toe.other (t : Toe X z) : Other (half z X) z (-8) (-1) := by
  have e : ArmPrice true (socket 3 z) X true 3 := t.free
  have r := e.move (halfPose z)
  have w : IsHalfTurn (halfPose z) := ⟨rfl,rfl⟩
  rw [w.switch] at r
  refine ⟨r,(card_image_of_injective _ (halfPose z).injective).trans t.size,?_⟩
  have l := t.endpt
  unfold Reach at l
  convert l.flip z using 1 <;> omega

end Hex.Honey.FourArms
